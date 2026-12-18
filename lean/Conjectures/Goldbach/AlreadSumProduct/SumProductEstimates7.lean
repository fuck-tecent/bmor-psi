import Conjectures.Goldbach.AlreadSumProduct.SumProductEstimates3
import Conjectures.Goldbach.AlreadSumProduct.DegreeOneCharPStep2
import Conjectures.Goldbach.AlreadSumProduct.SumProductEstimates4
import Conjectures.Goldbach.AlreadSumProduct.SumProductEstimates5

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

/-! 从和集与积集的基数界提取局部赋值信息。利用极小多项式描述代数扩张。由同一纤维中取值不同的概率上界控制条件熵。 -/

/- P.M23340 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open MvPolynomial IntermediateField
namespace SumImageSumLeSumOfSubsetOfNonnegTheory
section Poly
variable {σ : Type}
/-- 估计 m o 的上界。 -/ theorem sumBound_92 (m : σ →₀ ℕ) (o : σ) : m o ≤ m.sum fun _ e => e := by
  classical
  by_cases h : m o = 0
  · rw [h]
    exact Nat.zero_le _
  · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 h)
/-- 证明含和的等式。 -/ theorem finsuppEqSum_4 (m : σ →₀ ℕ) (o : σ) :
    ((m + Finsupp.single o 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
/-- 证明 p.coeff (m + Finsupp.single o 1) 非零。 -/ theorem coeffNeZero_10 {o : σ} {p : MvPolynomial σ ℤ} {m : σ →₀ ℕ} (hm : m ∈ (pderiv o p).support) :
    p.coeff (m + Finsupp.single o 1) ≠ 0 := by
  intro h0
  apply mem_support_iff.1 hm
  rw [coeff_pderiv, h0, zero_mul]
/-- 证明两组条件等价。 -/ theorem pderivIffSupport (o : σ) (p : MvPolynomial σ ℤ) : pderiv o p = 0 ↔ ∀ m ∈ p.support, m o = 0 := by
  classical
  constructor
  · intro h m hm
    by_contra hmo
    have hle : Finsupp.single o 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hmo)
    have hc : (pderiv o p).coeff (m - Finsupp.single o 1) = (0 : MvPolynomial σ ℤ).coeff (m - Finsupp.single o 1) := by
      rw [h]
    rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
    have hpos : (((m - Finsupp.single o 1 : σ →₀ ℕ) o : ℕ) : ℤ) + 1 ≠ 0 := by positivity
    exact (mem_support_iff.1 hm) ((mul_eq_zero.1 (hc.trans (by simp))).resolve_right hpos)
  · intro h
    ext m
    have hz : p.coeff (m + Finsupp.single o 1) = 0 := by
      by_contra hc
      have h' := h _ (mem_support_iff.2 hc)
      rw [Finsupp.add_apply, Finsupp.single_eq_same] at h'
      omega
    rw [coeff_pderiv, hz, zero_mul]
    simp
/-- 估计 (pderiv o p).totalDegree + 1 的上界。 -/ theorem pderivLeTotalDegree_11 (o : σ) (p : MvPolynomial σ ℤ) (h : pderiv o p ≠ 0) :
    (pderiv o p).totalDegree + 1 ≤ p.totalDegree := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup (pderiv o p).support
    (Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 h)) (fun s => s.sum fun _ e => e)
  have hle := le_totalDegree (mem_support_iff.2 (coeffNeZero_10 hm))
  rw [finsuppEqSum_4] at hle
  rw [totalDegree, hmax]
  exact hle
/-- 分类得 (pderiv o p).totalDegree ≤ p.totalDegree。 -/ theorem pderivEqZero (o : σ) (p : MvPolynomial σ ℤ) : (pderiv o p).totalDegree ≤ p.totalDegree := by
  by_cases h : pderiv o p = 0
  · rw [h, totalDegree_zero]
    exact Nat.zero_le _
  · have := pderivLeTotalDegree_11 o p h
    omega
/-- 估计 supportCoeff (pderiv o p) 的上界。 -/ theorem supportCoeffLeTotalDegree (o : σ) (p : MvPolynomial σ ℤ) : supportCoeff (pderiv o p) ≤ p.totalDegree * supportCoeff p := by
  classical
  unfold supportCoeff
  calc ∑ m ∈ (pderiv o p).support, ((pderiv o p).coeff m).natAbs
      ≤ ∑ m ∈ (pderiv o p).support, p.totalDegree * (p.coeff (m + Finsupp.single o 1)).natAbs := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hle := le_totalDegree (mem_support_iff.2 (coeffNeZero_10 hm))
        rw [finsuppEqSum_4] at hle
        have hmo := sumBound_92 m o
        rw [coeff_pderiv, Int.natAbs_mul, mul_comm]
        have habs : (((m o : ℕ) : ℤ) + 1).natAbs = m o + 1 := by
          have := Int.natAbs_of_nonneg (show (0 : ℤ) ≤ ((m o : ℕ) : ℤ) + 1 by positivity)
          omega
        rw [habs]
        exact Nat.mul_le_mul_right _ (by omega)
    _ = p.totalDegree * ∑ m ∈ (pderiv o p).support, (p.coeff (m + Finsupp.single o 1)).natAbs := by
        rw [Finset.mul_sum]
    _ ≤ p.totalDegree * ∑ m ∈ p.support, (p.coeff m).natAbs := by
        refine Nat.mul_le_mul_left _ ?_
        have hmapAux := Finset.sum_map (pderiv o p).support (addRightEmbedding (Finsupp.single o 1))
          (fun m => (p.coeff m).natAbs)
        simp only [addRightEmbedding_apply] at hmapAux
        rw [← hmapAux]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _
        intro m' hm'
        obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hm'
        exact mem_support_iff.2 (coeffNeZero_10 hm)
/-- 归纳得 c + 1 ≤ X ^ c。 -/ theorem addLePow_52 {X : ℕ} (hX : 2 ≤ X) (c : ℕ) : c + 1 ≤ X ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ]
    nlinarith
/-- 用多元多项式定义 mvPolyAux_977。 -/ def mvPolyAux_977 (l : List σ) (p : MvPolynomial σ ℤ) : MvPolynomial σ ℤ := l.foldr (fun o q => pderiv o q) p
/-- 归纳得所列各项总次数条件。 -/ theorem mvPolyLeTotalDegree_20 (l : List σ) (p : MvPolynomial σ ℤ) (h : mvPolyAux_977 l p ≠ 0) :
    (mvPolyAux_977 l p).totalDegree + l.length ≤ p.totalDegree ∧
      supportCoeff (mvPolyAux_977 l p) ≤ p.totalDegree ^ l.length * supportCoeff p := by
  induction l with
  | nil => simp [mvPolyAux_977]
  | cons o l ih =>
    have h' : pderiv o (mvPolyAux_977 l p) ≠ 0 := h
    have hq : mvPolyAux_977 l p ≠ 0 := by
      intro h0
      apply h'
      rw [h0, map_zero]
    obtain ⟨h1, h2⟩ := ih hq
    have h3 := pderivLeTotalDegree_11 o _ h'
    have h4 := supportCoeffLeTotalDegree o (mvPolyAux_977 l p)
    refine ⟨?_, ?_⟩
    · show (pderiv o (mvPolyAux_977 l p)).totalDegree + (l.length + 1) ≤ _
      omega
    · show supportCoeff (pderiv o (mvPolyAux_977 l p)) ≤ p.totalDegree ^ (l.length + 1) * supportCoeff p
      calc supportCoeff (pderiv o (mvPolyAux_977 l p)) ≤ (mvPolyAux_977 l p).totalDegree * supportCoeff (mvPolyAux_977 l p) := h4
        _ ≤ p.totalDegree * (p.totalDegree ^ l.length * supportCoeff p) := Nat.mul_le_mul (by omega) h2
        _ = p.totalDegree ^ (l.length + 1) * supportCoeff p := by ring
/-- 证明多项式的次数及系数界。 -/ theorem mvPolyAux_908 {X c : ℕ} (hX : 2 ≤ X) {p : MvPolynomial σ ℤ} (hp : MatDer X c p) (l : List σ)
    (h : mvPolyAux_977 l p ≠ 0) : MatDer X (c * c + c) (mvPolyAux_977 l p) := by
  obtain ⟨h1, h2⟩ := mvPolyLeTotalDegree_20 l p h
  obtain ⟨hd, hn⟩ := hp
  have hlen : l.length ≤ c := by omega
  refine ⟨by nlinarith, ?_⟩
  have hcXImpl := addLePow_52 hX c
  calc supportCoeff (mvPolyAux_977 l p) ≤ p.totalDegree ^ l.length * supportCoeff p := h2
    _ ≤ (c + 1) ^ c * X ^ c := by
        refine Nat.mul_le_mul ?_ hn
        calc p.totalDegree ^ l.length ≤ (c + 1) ^ l.length := Nat.pow_le_pow_left (by omega) _
          _ ≤ (c + 1) ^ c := Nat.pow_le_pow_right (Nat.succ_pos c) hlen
    _ ≤ (X ^ c) ^ c * X ^ c := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcXImpl c)
    _ = X ^ (c * c + c) := by rw [← pow_mul, ← pow_add]
/-- 归纳得 m o = 0。 -/ theorem valueEqZero_1033 (o : σ) (p : MvPolynomial σ ℤ) (hp : ∀ m ∈ p.support, m o = 0)
    (l : List σ) : ∀ m ∈ (mvPolyAux_977 l p).support, m o = 0 := by
  induction l with
  | nil => exact hp
  | cons o' l ih =>
    intro m hm
    have hm' : m ∈ (pderiv o' (mvPolyAux_977 l p)).support := hm
    have h := ih _ (mem_support_iff.2 (coeffNeZero_10 hm'))
    rw [Finsupp.add_apply] at h
    omega
/-- 选取 l 使 mvPolyAux_977 l p ≠ 0。 -/ theorem pderivEqZero_40 {R : Type} [CommRing R] (u : σ → R) (p : MvPolynomial σ ℤ) (hp : p ≠ 0)
    (hu : aeval u p = 0) : ∃ l : List σ, mvPolyAux_977 l p ≠ 0 ∧ aeval u (mvPolyAux_977 l p) = 0 ∧
      ∀ o, aeval u (pderiv o (mvPolyAux_977 l p)) = 0 → pderiv o (mvPolyAux_977 l p) = 0 := by
  classical
  have hex : ∃ n, ∃ l : List σ, mvPolyAux_977 l p ≠ 0 ∧ aeval u (mvPolyAux_977 l p) = 0 ∧
      (mvPolyAux_977 l p).totalDegree = n := ⟨_, [], hp, hu, rfl⟩
  obtain ⟨l, hAlgNeZero, hlu, hln⟩ := Nat.find_spec hex
  refine ⟨l, hAlgNeZero, hlu, fun o ho => ?_⟩
  by_contra hNeA
  have hlt := pderivLeTotalDegree_11 o _ hNeA
  exact Nat.find_min hex (m := (pderiv o (mvPolyAux_977 l p)).totalDegree) (by omega) ⟨o :: l, hNeA, ho, rfl⟩
end Poly
section Jacobian
/-- 化简左端为 0。 -/ theorem matrixEqZero_134 (subfieldInvFun : DerivationMvPolyCond_2) {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    {s : ℕ} (D : Fin s → Derivation ℤ K K) (u : ι → K) (e : Fin s → ι) (he : Function.Injective e)
    (Q : MvPolynomial ι ℤ) (hQ : Q ≠ 0) (hAevalEqZero_3 : aeval u Q = 0)
    (hout : ∀ o, o ∉ Set.range e → pderiv o Q = 0) :
    (Matrix.of fun a i => D i (u (e a))).det = 0 := by
  classical
  obtain ⟨l, hAlgNeZero, hlu, hminAux⟩ := pderivEqZero_40 u Q hQ hAevalEqZero_3
  have transcendentalAlgebraMap_9 : ∀ o, o ∉ Set.range e → pderiv o (mvPolyAux_977 l Q) = 0 := fun o ho =>
    (pderivIffSupport o _).2 (valueEqZero_1033 o Q ((pderivIffSupport o Q).1 (hout o ho)) l)
  have hallAux : ∃ a, aeval u (pderiv (e a) (mvPolyAux_977 l Q)) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hz : ∀ o, pderiv o (mvPolyAux_977 l Q) = 0 := by
      intro o
      by_cases ho : o ∈ Set.range e
      · obtain ⟨a, rfl⟩ := ho
        exact hminAux _ (hno a)
      · exact transcendentalAlgebraMap_9 o ho
    have hsupp : ∀ m ∈ (mvPolyAux_977 l Q).support, m = 0 := fun m hm =>
      Finsupp.ext fun o => (pderivIffSupport o _).1 (hz o) m hm
    have hR : mvPolyAux_977 l Q = C ((mvPolyAux_977 l Q).coeff 0) := by
      rw [← totalDegree_eq_zero_iff_eq_C]
      apply Nat.eq_zero_of_le_zero
      rw [totalDegree]
      apply Finset.sup_le
      intro m hm
      rw [hsupp m hm]
      simp
    have hc0 : (mvPolyAux_977 l Q).coeff 0 ≠ 0 := fun h0 => hAlgNeZero (by rw [hR, h0, map_zero])
    apply hc0
    have h := hlu
    rw [hR, aeval_C, eq_intCast] at h
    exact_mod_cast h
  obtain ⟨a₀, ha₀⟩ := hallAux
  apply Matrix.exists_vecMul_eq_zero_iff.1
  refine ⟨fun a => aeval u (pderiv (e a) (mvPolyAux_977 l Q)), fun h => ha₀ (congrFun h a₀), ?_⟩
  funext i
  have hcrAux := subfieldInvFun K ι (D i) u (mvPolyAux_977 l Q)
  rw [hlu, map_zero] at hcrAux
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
  calc ∑ a, aeval u (pderiv (e a) (mvPolyAux_977 l Q)) * D i (u (e a))
      = ∑ o ∈ Finset.univ.image e, aeval u (pderiv o (mvPolyAux_977 l Q)) * D i (u o) :=
        by rw [Finset.sum_image fun a _ b _ h => he h]
    _ = ∑ o, aeval u (pderiv o (mvPolyAux_977 l Q)) * D i (u o) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun o _ ho => ?_
        have hno : o ∉ Set.range e := fun ⟨a, ha⟩ => ho (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
        rw [transcendentalAlgebraMap_9 o hno, map_zero, zero_mul]
    _ = 0 := hcrAux.symm
/-- 选取 P 使 MatDer X (c * c + c) P。 -/ theorem aevalEq_205 (subfieldInvFun : DerivationMvPolyCond_2) {K : Type} [Field K] [CharZero K] {s : ℕ}
    (D : Fin s → Derivation ℤ K K) (v : Option (Fin s) → K) (j : Fin s)
    (h1 : (Matrix.of fun a i => D i (v (some a))).det ≠ 0)
    (h2 : (Matrix.of fun a i => D i (Function.update (fun i => v (some i)) j (v none) a)).det ≠ 0)
    {X c : ℕ} (hX : 2 ≤ X) (P₀ : MvPolynomial (Option (Fin s)) ℤ) (hP₀ : P₀ ≠ 0) (hs : MatDer X c P₀)
    (hvAux : aeval v P₀ = 0) :
    ∃ P, MatDer X (c * c + c) P ∧ aeval v P = 0 ∧ aeval v (pderiv none P) ≠ 0 ∧
      aeval v (pderiv (some j) P) ≠ 0 := by
  classical
  obtain ⟨l, hAlgNeZero, hlv, hminAux⟩ := pderivEqZero_40 v P₀ hP₀ hvAux
  refine ⟨_, mvPolyAux_908 hX hs l hAlgNeZero, hlv, fun h => h1 ?_, fun h => h2 ?_⟩
  · refine matrixEqZero_134 subfieldInvFun D v some (Option.some_injective _) _ hAlgNeZero hlv fun o ho => ?_
    cases o with
    | none => exact hminAux none h
    | some k => exact absurd ⟨k, rfl⟩ ho
  · let e : Fin s → Option (Fin s) := fun k => if k = j then none else some k
    have he : Function.Injective e := by
      intro k k' hk
      simp only [e] at hk
      split_ifs at hk with h₁ h₂ <;> simp_all
    have hdetAux := matrixEqZero_134 subfieldInvFun D v e he _ hAlgNeZero hlv fun o ho => by
      cases o with
      | none => exact absurd ⟨j, by simp [e]⟩ ho
      | some k =>
        by_cases hk : k = j
        · subst hk
          exact hminAux _ h
        · exact absurd ⟨k, by simp [e, hk]⟩ ho
    convert hdetAux using 3
    ext a i
    simp only [Matrix.of_apply, Function.update_apply, e]
    split_ifs <;> rfl
end Jacobian
end SumImageSumLeSumOfSubsetOfNonnegTheory
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end

/- P.M13555 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open Polynomial
/-- 估计范数的上界。 -/ theorem prodLeMultiset (M : ℝ) (hM : 1 ≤ M) (Z : Multiset ℂ) (hZImpl : ∀ z ∈ Z, ‖z‖ ≤ M) :
    ∀ k, ‖((Z.map fun z => X - C z).prod).coeff k‖ ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z := by
  induction Z using Multiset.induction_on with
  | empty =>
    intro k
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero, pow_zero, mul_one, coeff_one]
    split_ifs <;> simp
  | cons a Z ih =>
    intro k
    have hQ := ih fun z hz => hZImpl z (Multiset.mem_cons_of_mem hz)
    have ha : ‖a‖ ≤ M := hZImpl a (Multiset.mem_cons_self a Z)
    have hB : 0 ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z := by positivity
    have hMBound_8 : 2 ^ Multiset.card Z * M ^ Multiset.card Z ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z * M :=
      le_mul_of_one_le_right hB hM
    have hstep : 2 ^ (Multiset.card Z + 1) * M ^ (Multiset.card Z + 1) =
        2 ^ Multiset.card Z * M ^ Multiset.card Z * M + 2 ^ Multiset.card Z * M ^ Multiset.card Z * M := by
      rw [pow_succ, pow_succ]
      ring
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comm, hstep]
    rcases k with _ | k
    · rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, norm_mul, norm_neg]
      exact (mul_le_mul (hQ 0) ha (norm_nonneg _) hB).trans
        (le_add_of_nonneg_right (hB.trans hMBound_8))
    · rw [coeff_mul_X_sub_C]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      exact add_le_add ((hQ k).trans hMBound_8) (mul_le_mul (hQ (k + 1)) ha (norm_nonneg _) hB)
/-- 归纳得 ‖W.sum‖ ≤ Multiset.card W * M。 -/ theorem sumLeMultiset (M : ℝ) (W : Multiset ℂ) (hW : ∀ w ∈ W, ‖w‖ ≤ M) :
    ‖W.sum‖ ≤ Multiset.card W * M := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons a W ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have h1 := ih fun w hw => hW w (Multiset.mem_cons_of_mem hw)
    have h2 := hW a (Multiset.mem_cons_self a W)
    push_cast
    linarith [norm_add_le a W.sum]
/-- 证明 (N : ℝ) ≤ u ^ N。 -/ theorem powBoundAux_444 {u : ℝ} (hu : 2 ≤ u) (N : ℕ) : (N : ℝ) ≤ u ^ N := by
  have h : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self).le
  exact h.trans (pow_le_pow_left₀ (by norm_num) hu N)
/-- 证明 2 ^ d * (u ^ b) ^ d ≤ u ^ (N * b + N)。 -/ theorem powBoundAux_939 {u : ℝ} (hu : 2 ≤ u) {d N : ℕ} (b : ℕ) (hd : d ≤ N) :
    2 ^ d * (u ^ b) ^ d ≤ u ^ (N * b + N) := by
  calc 2 ^ d * (u ^ b) ^ d ≤ u ^ d * (u ^ b) ^ d := by gcongr
    _ = u ^ (d + b * d) := by rw [← pow_mul, ← pow_add]
    _ ≤ u ^ (N * b + N) := pow_le_pow_right₀ (by linarith) (by nlinarith)
/-- 证明 (p.map f).nextCoeff = f p.nextCoeff。 -/ theorem nontrivialAux_4.nextCoeffEq_2 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {p : R[X]}
    (hp : p.Monic) (f : R →+* S) : (p.map f).nextCoeff = f p.nextCoeff := by
  unfold nextCoeff
  rw [hp.natDegree_map]
  split_ifs <;> simp [coeff_map]
variable {s : ℕ}
/-- 选取 φ 使 φ y = a。 -/ theorem aEq_79 {y a : algebraicClosureIntegralClosure s} (hy : IsIntegral (mvPolyFractionRing_2 s) y)
    (ha : aeval a (minpoly (mvPolyFractionRing_2 s) y) = 0) : ∃ φ : algebraicClosureIntegralClosure s ≃ₐ[fractionRingAlgClosure s] algebraicClosureIntegralClosure s, φ y = a := by
  have nonnegGt : IsIntegral (fractionRingAlgClosure s) y := hy.tower_top
  have hF := minpoly.isIntegrallyClosed_eq_field_fractions' (fractionRingAlgClosure s) hy
  have oneLeExpExp : aeval a (minpoly (fractionRingAlgClosure s) y) = 0 := by
    rw [hF, aeval_map_algebraMap]
    exact ha
  exact minpoly.exists_algEquiv_of_root' nonnegGt.isAlgebraic oneLeExpExp
/-- 选取满足所列约束的 Z。 -/ theorem minpolyEqProd (y : integralClosureIntermediateField s) :
    ∃ Z : Multiset (integralClosureIntermediateField s), (minpoly (mvPolyFractionRing_2 s) y).map derivationAux_4 = (Z.map fun z => X - C z).prod ∧
      Multiset.card Z = (minpoly (mvPolyFractionRing_2 s) y).natDegree ∧
      ∀ z ∈ Z, ∃ φ : algebraicClosureIntegralClosure s ≃ₐ[fractionRingAlgClosure s] algebraicClosureIntegralClosure s, φ (y : algebraicClosureIntegralClosure s) = (z : algebraicClosureIntegralClosure s) := by
  have hyCImpl : IsIntegral (mvPolyFractionRing_2 s) (y : algebraicClosureIntegralClosure s) := y.2
  have hqCImpl : minpoly (mvPolyFractionRing_2 s) (y : algebraicClosureIntegralClosure s) = minpoly (mvPolyFractionRing_2 s) y :=
    minpoly.algebraMap_eq Subtype.val_injective y
  have hqm : (minpoly (mvPolyFractionRing_2 s) (y : algebraicClosureIntegralClosure s)).Monic := minpoly.monic hyCImpl
  set p := (minpoly (mvPolyFractionRing_2 s) (y : algebraicClosureIntegralClosure s)).map (algebraMap (mvPolyFractionRing_2 s) (algebraicClosureIntegralClosure s)) with hSpanEq
  have hpmAux : p.Monic := hqm.map _
  have hcard : Multiset.card p.roots = p.natDegree := splits_iff_card_roots.1 (IsAlgClosed.splits p)
  have hp : (p.roots.map fun a => X - C a).prod = p := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpmAux hcard
  have oneLeExpExp : ∀ a ∈ p.roots, aeval a (minpoly (mvPolyFractionRing_2 s) (y : algebraicClosureIntegralClosure s)) = 0 := fun a ha => by
    have h := (mem_roots'.1 ha).2
    rwa [IsRoot, hSpanEq, eval_map, ← aeval_def] at h
  have hint : ∀ a ∈ p.roots, IsIntegral (mvPolyFractionRing_2 s) a := fun a ha =>
    ⟨_, hqm, by rw [← aeval_def]; exact oneLeExpExp a ha⟩
  set Z : Multiset (integralClosureIntermediateField s) := p.roots.attach.map fun a => (⟨a.1, hint a.1 a.2⟩ : integralClosureIntermediateField s) with hZImpl
  refine ⟨Z, ?_, ?_, ?_⟩
  · apply Polynomial.map_injective (algebraMap (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s)) Subtype.val_injective
    have hL : ((minpoly (mvPolyFractionRing_2 s) y).map derivationAux_4).map (algebraMap (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s)) = p := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, ← hqCImpl]
    have hR : ((Z.map fun z => X - C z).prod).map (algebraMap (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s)) =
        (p.roots.map fun a => X - C a).prod := by
      rw [hZImpl, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map,
        ← Multiset.attach_map_val' p.roots (fun a => X - C a)]
      congr 1
      apply Multiset.map_congr rfl
      intro a _
      simp
    rw [hL, hR, hp]
  · rw [hZImpl, Multiset.card_map, Multiset.card_attach, hcard, hSpanEq, hqm.natDegree_map, hqCImpl]
  · intro z hz
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := Multiset.mem_map.1 (hZImpl ▸ hz)
    exact aEq_79 hyCImpl (oneLeExpExp a ha)
end Arithmetic.submoduleMatrix.NumberFieldSide
open Polynomial IntermediateField Arithmetic.submoduleMatrix.NumberFieldSide in
set_option synthInstance.maxHeartbeats 100000 in
/-- 证明条件 ArithSubmodMatrixCond_21。 -/ theorem Arithmetic.submoduleMatrix.NumberFieldSide.arithmeticSubmodMatrix_28 : Arithmetic.submoduleMatrix.NumberFieldSide.ArithSubmodMatrixCond_21 := by
  intro PtsBijOnCond YPairCond artinLSeries_9 b N s K _ y hy hX hN hH
  obtain ⟨Z, hZp, hZc, hNextCoeff⟩ := minpolyEqProd y
  have hyI : IsIntegral (mvPolyFractionRing_2 s) y := integralClosure.isIntegral y
  have hyCImpl : IsIntegral (mvPolyFractionRing_2 s) (y : algebraicClosureIntegralClosure s) := y.2
  have hqm : (minpoly (mvPolyFractionRing_2 s) y).Monic := minpoly.monic hyI
  have hqCImpl : minpoly (mvPolyFractionRing_2 s) (y : algebraicClosureIntegralClosure s) = minpoly (mvPolyFractionRing_2 s) y :=
    minpoly.algebraMap_eq Subtype.val_injective y
  have hF : minpoly (fractionRingAlgClosure s) (y : algebraicClosureIntegralClosure s) =
      (minpoly (mvPolyFractionRing_2 s) y).map (algebraMap (mvPolyFractionRing_2 s) (fractionRingAlgClosure s)) := by
    rw [← hqCImpl]
    exact minpoly.isIntegrallyClosed_eq_field_fractions' (fractionRingAlgClosure s) hyCImpl
  have hK : minpoly (fractionRingAlgClosure s) (⟨y, hy⟩ : K) = (minpoly (mvPolyFractionRing_2 s) y).map (algebraMap (mvPolyFractionRing_2 s) (fractionRingAlgClosure s)) := by
    rw [← hF]
    exact (minpoly.algebraMap_eq (algebraMap K (algebraicClosureIntegralClosure s)).injective ⟨y, hy⟩).symm
  have hIsIntegralEq : IsIntegral (fractionRingAlgClosure s) (⟨y, hy⟩ : K) := IsIntegral.of_finite _ _
  have hdegAux : (minpoly (mvPolyFractionRing_2 s) y).natDegree ≤ N := by
    have h := minpoly.natDegree_le (A := fractionRingAlgClosure s) (⟨y, hy⟩ : K)
    rw [hK, hqm.natDegree_map] at h
    exact h.trans hN
  have hHZ : ∀ z ∈ Z, DerivationMvPolyCond artinLSeries_9 b z := by
    intro z hz
    obtain ⟨φ, hφ⟩ := hNextCoeff z hz
    have hint : IsIntegral (mvPolyFractionRing_2 s) (φ (y : algebraicClosureIntegralClosure s)) := by
      rw [hφ]
      exact z.2
    have h := (PtsBijOnCond s artinLSeries_9 b b y y hX).2.2.2.2.2.2 φ hint hH
    have e : (⟨φ (y : algebraicClosureIntegralClosure s), hint⟩ : integralClosureIntermediateField s) = z := Subtype.ext hφ
    rwa [e] at h
  have hmapAux : ∀ χ : integralClosureIntermediateField s →+* ℂ,
      ((minpoly (mvPolyFractionRing_2 s) y).map derivationAux_4).map χ = ((Z.map χ).map fun w => X - C w).prod := by
    intro χ
    rw [hZp, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro z _
    simp
  have hu : ∀ r : ℝ, 1 ≤ r → (2 : ℝ) ≤ artinLSeries_9 * r := fun r hr => by
    have : (2 : ℝ) ≤ artinLSeries_9 := by exact_mod_cast hX
    nlinarith
  have hbound : ∀ (χ : integralClosureIntermediateField s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (derivationAux_4 (MvPolynomial.X i))‖ ≤ r) →
      ∀ w ∈ Z.map χ, ‖w‖ ≤ ((artinLSeries_9 : ℝ) * r) ^ b := by
    intro χ r hr hχ w hw
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
    exact hHZ z hz χ r hr hχ
  have hcoeff : ∀ k, DerivationMvPolyCond artinLSeries_9 (N * b + N) (derivationAux_4 ((minpoly (mvPolyFractionRing_2 s) y).coeff k)) := by
    intro k χ r hr hχ
    have e : χ (derivationAux_4 ((minpoly (mvPolyFractionRing_2 s) y).coeff k)) = (((Z.map χ).map fun w => X - C w).prod).coeff k := by
      rw [← hmapAux, coeff_map, coeff_map]
    rw [e]
    refine (prodLeMultiset _ (one_le_pow₀ (by linarith [hu r hr])) _ (hbound χ r hr hχ) k).trans ?_
    rw [Multiset.card_map, hZc]
    exact powBoundAux_939 (hu r hr) b hdegAux
  refine ⟨⟨hdegAux.trans ?_, fun k => ?_⟩, hdegAux, ?_, ?_⟩
  · calc N ≤ N * b + N := Nat.le_add_left _ _
      _ ≤ (s + 1) * (N * b + N) := Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
  · have h := (YPairCond artinLSeries_9 (N * b + N) s _ hX (hcoeff k)).2.2
    have e : (s + 1) * (N * b + N) = N * b + N + s * (N * b + N) := by ring
    rw [e]
    exact h
  · have htrAux := trace_eq_finrank_mul_minpoly_nextCoeff (fractionRingAlgClosure s) (⟨y, hy⟩ : K)
    refine ⟨(Module.finrank (fractionRingAlgClosure s)⟮(⟨y, hy⟩ : K)⟯ K : mvPolyFractionRing_2 s) * -(minpoly (mvPolyFractionRing_2 s) y).nextCoeff, ?_, ?_⟩
    · rw [htrAux, hK, nextCoeff_map (IsFractionRing.injective (mvPolyFractionRing_2 s) (fractionRingAlgClosure s)), map_mul, map_neg, map_natCast]
    · intro χ r hr hχ
      have hu0 : (0 : ℝ) ≤ artinLSeries_9 * r := by linarith [hu r hr]
      have hfd : Module.finrank (fractionRingAlgClosure s) (fractionRingAlgClosure s)⟮(⟨y, hy⟩ : K)⟯ = (minpoly (mvPolyFractionRing_2 s) y).natDegree := by
        rw [IntermediateField.adjoin.finrank hIsIntegralEq, hK, hqm.natDegree_map]
      have : Module.Free (fractionRingAlgClosure s) (fractionRingAlgClosure s)⟮(⟨y, hy⟩ : K)⟯ := Module.Free.of_divisionRing _ _
      have : Module.Free (fractionRingAlgClosure s)⟮(⟨y, hy⟩ : K)⟯ K := Module.Free.of_divisionRing _ _
      have hmul := Module.finrank_mul_finrank (fractionRingAlgClosure s) (fractionRingAlgClosure s)⟮(⟨y, hy⟩ : K)⟯ K
      have hnext : χ (derivationAux_4 (minpoly (mvPolyFractionRing_2 s) y).nextCoeff) = -(Z.map χ).sum := by
        rw [← nontrivialAux_4.nextCoeffEq_2 hqm, ← nontrivialAux_4.nextCoeffEq_2 (hqm.map _), hmapAux,
          multiset_prod_X_sub_C_nextCoeff]
      simp only [map_mul, map_neg, map_natCast]
      rw [hnext, neg_neg, norm_mul, Complex.norm_natCast]
      have hs := sumLeMultiset _ _ (hbound χ r hr hχ)
      rw [Multiset.card_map, hZc] at hs
      have hmdImpl : Module.finrank (fractionRingAlgClosure s)⟮(⟨y, hy⟩ : K)⟯ K * (minpoly (mvPolyFractionRing_2 s) y).natDegree ≤ N := by
        rw [mul_comm, ← hfd, hmul]
        exact hN
      have hFinrankEqBy_4 : ((Module.finrank (fractionRingAlgClosure s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ((minpoly (mvPolyFractionRing_2 s) y).natDegree : ℝ)) ≤ N := by
        exact_mod_cast hmdImpl
      calc (Module.finrank (fractionRingAlgClosure s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ‖(Z.map χ).sum‖
          ≤ (Module.finrank (fractionRingAlgClosure s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) *
            ((minpoly (mvPolyFractionRing_2 s) y).natDegree * ((artinLSeries_9 : ℝ) * r) ^ b) :=
            mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
        _ = ((Module.finrank (fractionRingAlgClosure s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ((minpoly (mvPolyFractionRing_2 s) y).natDegree : ℝ)) *
            ((artinLSeries_9 : ℝ) * r) ^ b := by ring
        _ ≤ N * ((artinLSeries_9 : ℝ) * r) ^ b := mul_le_mul_of_nonneg_right hFinrankEqBy_4 (pow_nonneg hu0 _)
        _ ≤ ((artinLSeries_9 : ℝ) * r) ^ N * ((artinLSeries_9 : ℝ) * r) ^ b :=
            mul_le_mul_of_nonneg_right (powBoundAux_444 (hu r hr) N) (pow_nonneg hu0 _)
        _ = ((artinLSeries_9 : ℝ) * r) ^ (b + N) := by rw [← pow_add, add_comm]
  · by_cases hy0 : y = 0
    · have h0 : ∀ c, DerivationMvPolyCond artinLSeries_9 c (0 : integralClosureIntermediateField s) := fun c χ r hr _ => by
        rw [map_zero, norm_zero]
        exact pow_nonneg (by linarith [hu r hr]) _
      refine ⟨0, 0, by simp, by simp [hy0], fun h => absurd hy0 h, ?_, h0 _⟩
      rw [map_zero]
      exact h0 _
    · have hd0Aux : 0 < (minpoly (mvPolyFractionRing_2 s) y).natDegree := minpoly.natDegree_pos hyI
      refine ⟨(minpoly (mvPolyFractionRing_2 s) y).coeff 0, -aeval y (divX (minpoly (mvPolyFractionRing_2 s) y)), ?_, ?_,
        fun _ h => ?_,
        (PtsBijOnCond s artinLSeries_9 (N * b + N) (2 * (N * b + N)) (derivationAux_4 ((minpoly (mvPolyFractionRing_2 s) y).coeff 0)) y hX).1 (hcoeff 0) (by omega), ?_⟩
      · have e : ((-aeval y (divX (minpoly (mvPolyFractionRing_2 s) y)) : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) =
            -aeval (y : algebraicClosureIntegralClosure s) (divX (minpoly (mvPolyFractionRing_2 s) y)) := by
          rw [show ((-aeval y (divX (minpoly (mvPolyFractionRing_2 s) y)) : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) =
            -((aeval y (divX (minpoly (mvPolyFractionRing_2 s) y)) : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) from rfl]
          congr 1
          exact (aeval_algHom_apply (integralClosureIntermediateField s).val y _).symm
        have e2 : aeval (y : algebraicClosureIntegralClosure s) (divX (minpoly (mvPolyFractionRing_2 s) y)) =
            K.val (aeval (⟨y, hy⟩ : K) ((divX (minpoly (mvPolyFractionRing_2 s) y)).map (algebraMap (mvPolyFractionRing_2 s) (fractionRingAlgClosure s)))) := by
          rw [← aeval_algHom_apply, aeval_map_algebraMap]
          rfl
        rw [e, e2]
        exact neg_mem (aeval (⟨y, hy⟩ : K) _).2
      · have h0 := minpoly.aeval (mvPolyFractionRing_2 s) y
        have h := congrArg (aeval y) (divX_mul_X_add (minpoly (mvPolyFractionRing_2 s) y))
        rw [h0, map_add, map_mul, aeval_X, aeval_C] at h
        linear_combination h
      · have nonnegGt : IsIntegral (fractionRingAlgClosure s) (y : algebraicClosureIntegralClosure s) := hyCImpl.tower_top
        have hSubtypeDistinct_2 : (y : algebraicClosureIntegralClosure s) ≠ 0 := fun h' => hy0 (Subtype.ext h')
        have h1 := minpoly.coeff_zero_ne_zero nonnegGt hSubtypeDistinct_2
        rw [hF, coeff_map, h, map_zero] at h1
        exact h1 rfl
      · intro χ r hr hχ
        have hu0 : (0 : ℝ) ≤ artinLSeries_9 * r := by linarith [hu r hr]
        have hsum : aeval y (divX (minpoly (mvPolyFractionRing_2 s) y)) =
            ∑ i ∈ Finset.range (minpoly (mvPolyFractionRing_2 s) y).natDegree, derivationAux_4 ((minpoly (mvPolyFractionRing_2 s) y).coeff (i + 1)) * y ^ i := by
          rw [aeval_eq_sum_range' (show (divX (minpoly (mvPolyFractionRing_2 s) y)).natDegree < (minpoly (mvPolyFractionRing_2 s) y).natDegree by
            rw [natDegree_divX_eq_natDegree_tsub_one]; omega)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [coeff_divX, Algebra.smul_def]
        rw [hsum, map_neg, map_sum, norm_neg]
        calc ‖∑ i ∈ Finset.range (minpoly (mvPolyFractionRing_2 s) y).natDegree,
              χ (derivationAux_4 ((minpoly (mvPolyFractionRing_2 s) y).coeff (i + 1)) * y ^ i)‖
            ≤ ∑ i ∈ Finset.range (minpoly (mvPolyFractionRing_2 s) y).natDegree,
              ‖χ (derivationAux_4 ((minpoly (mvPolyFractionRing_2 s) y).coeff (i + 1)) * y ^ i)‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.range (minpoly (mvPolyFractionRing_2 s) y).natDegree,
              ((artinLSeries_9 : ℝ) * r) ^ (N * b + N) * ((artinLSeries_9 : ℝ) * r) ^ (N * b) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [map_mul, map_pow, norm_mul, norm_pow]
            refine mul_le_mul (hcoeff (i + 1) χ r hr hχ) ?_ (pow_nonneg (norm_nonneg _) _) (pow_nonneg hu0 _)
            calc ‖χ y‖ ^ i ≤ (((artinLSeries_9 : ℝ) * r) ^ b) ^ i := pow_le_pow_left₀ (norm_nonneg _) (hH χ r hr hχ) i
              _ ≤ (((artinLSeries_9 : ℝ) * r) ^ b) ^ N :=
                pow_le_pow_right₀ (one_le_pow₀ (by linarith [hu r hr])) (by have := Finset.mem_range.1 hi; omega)
              _ = ((artinLSeries_9 : ℝ) * r) ^ (N * b) := by rw [← pow_mul, Nat.mul_comm b N]
          _ = (minpoly (mvPolyFractionRing_2 s) y).natDegree * (((artinLSeries_9 : ℝ) * r) ^ (N * b + N) * ((artinLSeries_9 : ℝ) * r) ^ (N * b)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ((artinLSeries_9 : ℝ) * r) ^ N * (((artinLSeries_9 : ℝ) * r) ^ (N * b + N) * ((artinLSeries_9 : ℝ) * r) ^ (N * b)) :=
            mul_le_mul_of_nonneg_right ((Nat.cast_le.2 hdegAux).trans (powBoundAux_444 (hu r hr) N))
              (mul_nonneg (pow_nonneg hu0 _) (pow_nonneg hu0 _))
          _ = ((artinLSeries_9 : ℝ) * r) ^ (2 * (N * b + N)) := by
            rw [← pow_add, ← pow_add]
            congr 1
            ring
end
end

/- P.M40339 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
/-- 证明 2 ≤ (X : ℝ) * r。 -/ theorem mulBoundAux_217 {X : ℕ} (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) : 2 ≤ (X : ℝ) * r := by
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith
/-- 给出 f P 的等价表达式。 -/ theorem mvPolyEq_210 {σ A : Type} [CommRing A] (f : MvPolynomial σ ℤ →+* A) (P : MvPolynomial σ ℤ) :
    f P = MvPolynomial.aeval (fun i => f (MvPolynomial.X i)) P := by
  induction P using MvPolynomial.induction_on
  · exact (RingHom.congr_fun (RingHom.ext_int (f.comp MvPolynomial.C) (algebraMap ℤ A)) _).trans
      (MvPolynomial.aeval_C _ _).symm
  · simp_all
  · simp_all
/-- 估计 ‖MvPolynomial.aeval z P‖ 的上界。 -/ theorem mvPolyLeSupportCoeff_3 {ι : Type} (P : MvPolynomial ι ℤ) (z : ι → ℂ) {R : ℝ} {a : ℕ}
    (hR : 1 ≤ R) (hz : ∀ i, ‖z i‖ ≤ R) (hP : P.totalDegree ≤ a) :
    ‖MvPolynomial.aeval z P‖ ≤ (supportCoeff P : ℝ) * R ^ a := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, supportCoeff, Nat.cast_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  have hd' : ∑ i ∈ d.support, d i ≤ a := (MvPolynomial.le_totalDegree hd).trans hP
  have hc : ∀ c : ℤ, ‖algebraMap ℤ ℂ c‖ = (c.natAbs : ℝ) := fun c => by
    simp [Nat.cast_natAbs]
  rw [norm_mul, norm_prod, hc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc ∏ i ∈ d.support, ‖z i ^ d i‖ = ∏ i ∈ d.support, ‖z i‖ ^ d i := by simp [norm_pow]
    _ ≤ ∏ i ∈ d.support, R ^ d i := by
      gcongr with i
      exact hz i
    _ = R ^ ∑ i ∈ d.support, d i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ R ^ a := pow_le_pow_right₀ hR hd'
namespace DerivationMvPolyCond
variable {X a b s : ℕ} {y y' : integralClosureIntermediateField s}
/-- 证明各复数值环同态下的模长界。 -/ theorem mono (h : DerivationMvPolyCond X a y) (hX : 2 ≤ X) (hab : a ≤ b) : DerivationMvPolyCond X b y := by
  intro χ r hr ht
  exact (h χ r hr ht).trans (pow_le_pow_right₀ (by linarith [mulBoundAux_217 hX hr]) hab)
set_option synthInstance.maxHeartbeats 100000 in
/-- 证明各复数值环同态下的模长界。 -/ theorem exAlgClos (h : DerivationMvPolyCond X b y) : DerivationMvPolyCond X b (-y) := by
  intro χ r hr ht
  rw [map_neg, norm_neg]
  exact h χ r hr ht
set_option synthInstance.maxHeartbeats 100000 in
/-- 证明各复数值环同态下的模长界。 -/ theorem add (h : DerivationMvPolyCond X a y) (h' : DerivationMvPolyCond X b y') (hX : 2 ≤ X) : DerivationMvPolyCond X (max a b + 1) (y + y') := by
  intro χ r hr ht
  have h2 := mulBoundAux_217 hX hr
  have h1 : 1 ≤ (X : ℝ) * r := by linarith
  have e1 := (h χ r hr ht).trans (pow_le_pow_right₀ h1 (le_max_left a b))
  have e2 := (h' χ r hr ht).trans (pow_le_pow_right₀ h1 (le_max_right a b))
  have e3A := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith : (0 : ℝ) ≤ X * r) (max a b))
  rw [map_add, pow_succ]
  linarith [norm_add_le (χ y) (χ y')]
/-- 证明各复数值环同态下的模长界。 -/ theorem mul (h : DerivationMvPolyCond X a y) (h' : DerivationMvPolyCond X b y') : DerivationMvPolyCond X (a + b) (y * y') := by
  intro χ r hr ht
  rw [map_mul, norm_mul, pow_add]
  exact mul_le_mul (h χ r hr ht) (h' χ r hr ht) (norm_nonneg _)
    (pow_nonneg (mul_nonneg (Nat.cast_nonneg X) (by linarith)) _)
/-- 证明各复数值环同态下的模长界。 -/ theorem derivationAux_64 (hX : 2 ≤ X) {P : mvPolyFractionRing_2 s} (hP : MatDer X b P) : DerivationMvPolyCond X b (derivationAux_4 P) := by
  intro χ r hr ht
  rw [show χ (derivationAux_4 P) = _ from mvPolyEq_210 (χ.comp derivationAux_4) P]
  refine (mvPolyLeSupportCoeff_3 P _ hr ht hP.1).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP.2) (pow_nonneg (by linarith) _)
/-- 证明各复数值环同态下的模长界。 -/ theorem mvPolyAeval_36 (hX : 2 ≤ X) {ι : Type} {P : MvPolynomial ι ℤ} {v : ι → integralClosureIntermediateField s} (hP : MatDer X a P)
    (hvAux : ∀ i, DerivationMvPolyCond X b (v i)) : DerivationMvPolyCond X (a + a * b) (MvPolynomial.aeval v P) := by
  intro χ r hr ht
  have h1 : 1 ≤ (X : ℝ) * r := by linarith [mulBoundAux_217 hX hr]
  have hR : 1 ≤ ((X : ℝ) * r) ^ b := one_le_pow₀ h1
  have e : χ (MvPolynomial.aeval v P) = MvPolynomial.aeval (fun i => χ (v i)) P := by
    simpa using mvPolyEq_210 (χ.comp (MvPolynomial.aeval v).toRingHom) P
  rw [e]
  refine (mvPolyLeSupportCoeff_3 P _ hR (fun i => hvAux i χ r hr ht) hP.1).trans ?_
  rw [pow_add, ← pow_mul, mul_comm b a]
  have hOneStrictBound_4 : (supportCoeff P : ℝ) ≤ ((X : ℝ) * r) ^ a :=
    (by exact_mod_cast hP.2 : (supportCoeff P : ℝ) ≤ (X : ℝ) ^ a).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) a)
  exact mul_le_mul_of_nonneg_right hOneStrictBound_4 (pow_nonneg (by linarith) _)
/-- 证明各复数值环同态下的模长界。 -/ theorem restrictScalarsIntegralClosure (h : DerivationMvPolyCond X b y) (φ : algebraicClosureIntegralClosure s ≃ₐ[fractionRingAlgClosure s] algebraicClosureIntegralClosure s) (hφ : IsIntegral (mvPolyFractionRing_2 s) (φ y)) :
    DerivationMvPolyCond X b (⟨φ y, hφ⟩ : integralClosureIntermediateField s) := by
  intro χ r hr ht
  let f : integralClosureIntermediateField s →ₐ[mvPolyFractionRing_2 s] algebraicClosureIntegralClosure s :=
    ((φ : algebraicClosureIntegralClosure s →ₐ[fractionRingAlgClosure s] algebraicClosureIntegralClosure s).restrictScalars (mvPolyFractionRing_2 s)).comp
      (integralClosure (mvPolyFractionRing_2 s) (algebraicClosureIntegralClosure s)).val
  let ψ : integralClosureIntermediateField s →ₐ[mvPolyFractionRing_2 s] integralClosureIntermediateField s := f.codRestrict (integralClosure (mvPolyFractionRing_2 s) (algebraicClosureIntegralClosure s)) fun w =>
    IsIntegral.map ((φ : algebraicClosureIntegralClosure s →ₐ[fractionRingAlgClosure s] algebraicClosureIntegralClosure s).restrictScalars (mvPolyFractionRing_2 s)) w.2
  have hψ : ∀ p, ψ (derivationAux_4 p) = derivationAux_4 p := fun p => ψ.commutes p
  have := h (χ.comp (ψ : integralClosureIntermediateField s →+* integralClosureIntermediateField s)) r hr fun i => by
    show ‖χ (ψ (derivationAux_4 (MvPolynomial.X i)))‖ ≤ r
    rw [hψ]
    exact ht i
  exact this
end DerivationMvPolyCond
/-- 证明条件 MaxDerivationCond。 -/ theorem finrankBoundFinrankNonneg : MaxDerivationCond := by
  intro s X a b y y' hX
  exact ⟨fun h hab => h.mono hX hab, fun h => h.exAlgClos, fun h h' => h.add h' hX, fun h h' => h.mul h',
    fun P hP => DerivationMvPolyCond.derivationAux_64 hX hP, fun ι P v hP hvAux => DerivationMvPolyCond.mvPolyAeval_36 hX hP hvAux,
    fun φ hφ h => h.restrictScalarsIntegralClosure φ hφ⟩
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end

/- P.M14158 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open MvPolynomial
/-- 证明单射性。 -/ theorem injectiveAlgebraMap_6 (s : ℕ) : Function.Injective (algebraMap (mvPolyFractionRing_2 s) (integralClosureIntermediateField s)) := by
  intro x y h
  have h' := congrArg Subtype.val h
  have e : ∀ z, ((algebraMap (mvPolyFractionRing_2 s) (integralClosureIntermediateField s) z : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) =
      algebraMap (fractionRingAlgClosure s) (algebraicClosureIntegralClosure s) (algebraMap (mvPolyFractionRing_2 s) (fractionRingAlgClosure s) z) := fun z => by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  rw [e, e] at h'
  exact IsFractionRing.injective (mvPolyFractionRing_2 s) (fractionRingAlgClosure s) ((algebraMap (fractionRingAlgClosure s) (algebraicClosureIntegralClosure s)).injective h')
/-- 证明条件 Module.IsTorsionFree R A。 -/ theorem isTorsionFreeAux_2 {R A : Type} [CommRing R] [Nontrivial R] [CommRing A] [IsDomain A]
    [Algebra R A] (h : Function.Injective (algebraMap R A)) : Module.IsTorsionFree R A :=
  ⟨fun r hr x y hxy => by
    have h0 : algebraMap R A r ≠ 0 := fun h0 => hr.ne_zero (h (h0.trans (map_zero _).symm))
    simp only [Algebra.smul_def] at hxy
    exact mul_left_cancel₀ h0 hxy⟩
end Arithmetic.submoduleMatrix.NumberFieldSide
open Arithmetic.submoduleMatrix.NumberFieldSide MvPolynomial in
/-- 证明条件 DerivationMvPolyCond_3。 -/ theorem Arithmetic.submoduleMatrix.NumberFieldSide.arithmeticSubmodMatrix_10 : Arithmetic.submoduleMatrix.NumberFieldSide.DerivationMvPolyCond_3 := by
  intro s t
  classical
  let f : mvPolyFractionRing_2 s →+* ℂ := eval₂Hom (Int.castRingHom ℂ) t
  haveI : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  haveI : Algebra.IsIntegral (mvPolyFractionRing_2 s) (integralClosureIntermediateField s) := ⟨fun x => integralClosure.isIntegral x⟩
  obtain ⟨Q, -, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := integralClosureIntermediateField s) (RingHom.ker f) ⊥
    (fun a ha => by
      change algebraMap (mvPolyFractionRing_2 s) (integralClosureIntermediateField s) a ∈ (⊥ : Ideal (integralClosureIntermediateField s)) at ha
      rw [Ideal.mem_bot, ← map_zero (algebraMap (mvPolyFractionRing_2 s) (integralClosureIntermediateField s))] at ha
      rw [injectiveAlgebraMap_6 s ha]
      exact zero_mem _)
  have hQ' : Q.comap (algebraMap (mvPolyFractionRing_2 s) (integralClosureIntermediateField s)) = RingHom.ker f := hQ
  haveI := hQp
  haveI : IsDomain (integralClosureIntermediateField s ⧸ Q) := Ideal.Quotient.isDomain Q
  letI : Algebra (mvPolyFractionRing_2 s ⧸ Q.comap (algebraMap (mvPolyFractionRing_2 s) (integralClosureIntermediateField s))) (integralClosureIntermediateField s ⧸ Q) :=
    (Ideal.quotientMap Q (algebraMap (mvPolyFractionRing_2 s) (integralClosureIntermediateField s)) le_rfl).toAlgebra
  haveI : Algebra.IsIntegral (mvPolyFractionRing_2 s ⧸ Q.comap (algebraMap (mvPolyFractionRing_2 s) (integralClosureIntermediateField s))) (integralClosureIntermediateField s ⧸ Q) := ⟨fun z => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨q, hqm, hqe⟩ := integralClosure.isIntegral x
    refine ⟨q.map (Ideal.Quotient.mk _), hqm.map _, ?_⟩
    rw [Polynomial.eval₂_map, RingHom.algebraMap_toAlgebra, Ideal.quotientMap_comp_mk, ← Polynomial.hom_eval₂,
      hqe, map_zero]⟩
  haveI : Module.IsTorsionFree (mvPolyFractionRing_2 s ⧸ Q.comap (algebraMap (mvPolyFractionRing_2 s) (integralClosureIntermediateField s))) (integralClosureIntermediateField s ⧸ Q) :=
    isTorsionFreeAux_2 Ideal.quotientMap_injective
  haveI : Algebra.IsAlgebraic (mvPolyFractionRing_2 s ⧸ Q.comap (algebraMap (mvPolyFractionRing_2 s) (integralClosureIntermediateField s))) (integralClosureIntermediateField s ⧸ Q) :=
    Algebra.IsIntegral.isAlgebraic
  have H : ∀ a ∈ Q.comap (algebraMap (mvPolyFractionRing_2 s) (integralClosureIntermediateField s)), f a = 0 := fun a ha => by
    rw [hQ'] at ha
    exact (RingHom.mem_ker).1 ha
  letI : Algebra (mvPolyFractionRing_2 s ⧸ Q.comap (algebraMap (mvPolyFractionRing_2 s) (integralClosureIntermediateField s))) ℂ :=
    (Ideal.Quotient.lift (Q.comap (algebraMap (mvPolyFractionRing_2 s) (integralClosureIntermediateField s))) f H).toAlgebra
  haveI : Module.IsTorsionFree (mvPolyFractionRing_2 s ⧸ Q.comap (algebraMap (mvPolyFractionRing_2 s) (integralClosureIntermediateField s))) ℂ :=
    isTorsionFreeAux_2 (RingHom.lift_injective_of_ker_le_ideal _ H hQ'.ge)
  let φ : (integralClosureIntermediateField s ⧸ Q) →ₐ[mvPolyFractionRing_2 s ⧸ Q.comap (algebraMap (mvPolyFractionRing_2 s) (integralClosureIntermediateField s))] ℂ := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk Q), fun i => ?_⟩
  have e : Ideal.Quotient.mk Q (algebraMap (mvPolyFractionRing_2 s) (integralClosureIntermediateField s) (X i)) =
      algebraMap (mvPolyFractionRing_2 s ⧸ Q.comap (algebraMap (mvPolyFractionRing_2 s) (integralClosureIntermediateField s))) (integralClosureIntermediateField s ⧸ Q)
        (Ideal.Quotient.mk _ (X i)) := by
    rw [RingHom.algebraMap_toAlgebra, Ideal.quotientMap_mk]
  change φ (Ideal.Quotient.mk Q (algebraMap (mvPolyFractionRing_2 s) (integralClosureIntermediateField s) (X i))) = t i
  rw [e, φ.commutes, RingHom.algebraMap_toAlgebra, Ideal.Quotient.lift_mk]
  simp [f]
end
end

/- P.M54134 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open Polynomial
/-- 选取 y 使 q.IsRoot y。 -/ theorem isRootEqC (s : ℕ) (χ : integralClosureIntermediateField s →+* ℂ) (c : ℂ) :
    ∀ (n : ℕ) (q : Polynomial (integralClosureIntermediateField s)), q.natDegree = n → q.Monic → (q.map χ).IsRoot c →
      ∃ y, q.IsRoot y ∧ χ y = c := by
  intro n
  induction n with
  | zero =>
    intro q hdegAux hq hc
    rw [Polynomial.eq_one_of_monic_natDegree_zero hq hdegAux, Polynomial.map_one] at hc
    simp at hc
  | succ n ih =>
    intro q hdegAux hq hc
    set ι := algebraMap (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s)
    have coeffAux_54 : (q.map ι).natDegree = n + 1 := by rw [hq.natDegree_map, hdegAux]
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (q.map ι)
      (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)).ne'
    have hzAImpl : IsIntegral (integralClosureIntermediateField s) z := ⟨q, hq, by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hz⟩
    have hLogLeR_2 : IsIntegral (mvPolyFractionRing_2 s) z := isIntegral_trans z hzAImpl
    let y₁ : integralClosureIntermediateField s := ⟨z, hLogLeR_2⟩
    have hy₁ : q.IsRoot y₁ := by
      apply Subtype.val_injective
      change ι (q.eval y₁) = ι 0
      rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      exact hz
    set q₁ := q /ₘ (X - C y₁)
    have hfac : (X - C y₁) * q₁ = q := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hy₁
    have hq₁ : q₁.Monic := Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C y₁) (by rw [hfac]; exact hq)
    have hNatDegreeEq_5 : q₁.natDegree = n := by
      rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C y₁), hdegAux, Polynomial.natDegree_X_sub_C]
      omega
    have hmapAux : (q.map χ).eval c = (c - χ y₁) * (q₁.map χ).eval c := by
      rw [← hfac, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Polynomial.IsRoot, hmapAux] at hc
    rcases mul_eq_zero.mp hc with h | h
    · exact ⟨y₁, hy₁, (sub_eq_zero.mp h).symm⟩
    · obtain ⟨y, hy, hyc⟩ := ih q₁ hNatDegreeEq_5 hq₁ h
      refine ⟨y, ?_, hyc⟩
      rw [Polynomial.IsRoot, ← hfac, Polynomial.eval_mul]
      rw [Polynomial.IsRoot] at hy
      rw [hy, mul_zero]
/-- 证明条件 PolyMonicCond_2。 -/ theorem natDegreeAux : PolyMonicCond_2 := fun s q χ c hq hc =>
  isRootEqC s χ c q.natDegree q rfl hq hc
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end

/- P.M49278 -/
section
noncomputable section
namespace Corollaries.SumProduct.MulLogNonposHttTheory
open Finset Real SuppLamTheory
open scoped Classical
variable {Ω Ω₁ Ω₂ α β : Type}
/-- 给出 μ.massOf E 的等价表达式。 -/ private theorem suppEq_14 (μ : FiniteLaw Ω) (lam : Ω → α) (E : Ω → Prop) :
    μ.massOf E = ∑ l ∈ μ.supp.image lam, μ.massOf (fun ω => lam ω = l ∧ E ω) := by
  unfold FiniteLaw.massOf
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image lam) (g := lam)
    (fun ω hω => Finset.mem_image_of_mem lam (Finset.mem_filter.mp hω).1)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.filter_filter]
  congr 1
  ext ω
  simp only [Finset.mem_filter]
  tauto
/-- 证明 μ.massOf E ≤ μ.massOf F。 -/ private theorem unfoldMatrixLe (μ : FiniteLaw Ω) (hμ : μ.IsProbability) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.massOf E ≤ μ.massOf F :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.monotone_filter_right _ fun ω _ hω => h ω hω)
    fun ω _ _ => hμ.1 ω
/-- 证明 μ.massOf E 非负。 -/ private theorem valueNonneg_44 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (E : Ω → Prop) : 0 ≤ μ.massOf E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω
/-- 证明 a ≤ m * logAux_22 (a / m)。 -/ private theorem aLeLog_2 {a m : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) :
    a ≤ m * logAux_22 (a / m) := by
  rcases (ha.trans ham).eq_or_lt with hm | hm
  · subst hm; linarith
  have hq0Aux : 0 ≤ a / m := div_nonneg ha hm.le
  have hq1Aux : a / m ≤ 1 := (div_le_one hm).mpr ham
  have diffExp : a / m * Real.log (a / m) ≤ 0 := Real.mul_log_nonpos hq0Aux hq1Aux
  have : m * (a / m) = a := by field_simp
  unfold logAux_22
  nlinarith
/-- 证明 logAux_22 q ≤ 1。 -/ private theorem logLeOne_3 {q : ℝ} (hq : 0 ≤ q) : logAux_22 q ≤ 1 := by
  unfold logAux_22
  rcases hq.eq_or_lt with h | h
  · subst h; simp
  have := Real.one_sub_inv_le_log_of_pos h
  have h2 : q * (1 - q⁻¹) ≤ q * Real.log q := mul_le_mul_of_nonneg_left this h.le
  have h3 : q * (1 - q⁻¹) = q - 1 := by field_simp
  linarith
/-- 证明 suppImage_2 μ X lam R ≤ 2。 -/ private theorem suppImageBound_4 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (X : Ω → ℤ) (lam : Ω → α) (R : ℝ) :
    suppImage_2 μ X lam R ≤ 2 := by
  have honeA : ∑ l ∈ μ.supp.image lam, μ.massOf (fun ω => lam ω = l) = 1 := by
    have := suppEq_14 μ lam (fun _ => True)
    simp only [and_true] at this
    rw [← this]
    unfold FiniteLaw.massOf
    simpa using hμ.2
  have side : ∀ s : ℤ, ∑ l ∈ μ.supp.image lam, μ.massOf (fun ω => lam ω = l) *
      logAux_22 (μ.massOf (fun ω => lam ω = l ∧ R < ((s * X ω : ℤ) : ℝ)) / μ.massOf (fun ω => lam ω = l))
        ≤ 1 := by
    intro s
    calc _ ≤ ∑ l ∈ μ.supp.image lam, μ.massOf (fun ω => lam ω = l) * 1 := by
          refine Finset.sum_le_sum fun l _ => ?_
          have hm := valueNonneg_44 μ hμ (fun ω => lam ω = l)
          have ha := valueNonneg_44 μ hμ (fun ω => lam ω = l ∧ R < ((s * X ω : ℤ) : ℝ))
          exact mul_le_mul_of_nonneg_left (logLeOne_3 (div_nonneg ha hm)) hm
      _ = 1 := by simpa using honeA
  unfold suppImage_2
  rw [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ -1)]
  linarith [side 1, side (-1)]
/-- 以 suppImage_2 μ X lam t 作为事件权重的上界。 -/ private theorem suppImageBound_2 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (X : Ω → ℤ) (lam : Ω → α) {t : ℝ}
    (ht : 0 ≤ t) : μ.massOf (fun ω => t < |(X ω : ℝ)|) ≤ suppImage_2 μ X lam t := by
  have split : μ.massOf (fun ω => t < |(X ω : ℝ)|) =
      μ.massOf (fun ω => t < ((1 * X ω : ℤ) : ℝ)) + μ.massOf (fun ω => t < ((-1 * X ω : ℤ) : ℝ)) := by
    unfold FiniteLaw.massOf
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    push_cast
    simp only [one_mul, neg_one_mul, lt_abs]
    by_cases h1 : t < (X ω : ℝ) <;> by_cases h2 : t < -(X ω : ℝ)
    · exfalso; linarith
    all_goals simp [h1, h2]
  have side : ∀ s : ℤ, μ.massOf (fun ω => t < ((s * X ω : ℤ) : ℝ)) ≤
      ∑ l ∈ μ.supp.image lam, μ.massOf (fun ω => lam ω = l) *
        logAux_22 (μ.massOf (fun ω => lam ω = l ∧ t < ((s * X ω : ℤ) : ℝ)) / μ.massOf (fun ω => lam ω = l)) := by
    intro s
    rw [suppEq_14 μ lam]
    refine Finset.sum_le_sum fun l _ => aLeLog_2 (valueNonneg_44 μ hμ _) ?_
    exact unfoldMatrixLe μ hμ fun ω h => h.1
  rw [split]
  unfold suppImage_2
  rw [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ -1)]
  exact add_le_add (side 1) (side (-1))
/-- 证明 |(n : ℝ)| = (n.natAbs : ℝ)。 -/ private theorem natAbsEq_30 (n : ℤ) : |(n : ℝ)| = (n.natAbs : ℝ) := by
  rw [Nat.cast_natAbs, Int.cast_abs]
/-- 化简左端为 0。 -/ private theorem valueEqZero_1180 (μ : FiniteLaw Ω) (X : Ω → ℤ) (T : ℕ)
    (hT : ∀ ω ∈ μ.supp, (X ω).natAbs ≤ T) : μ.massOf (fun ω => (T : ℝ) < |(X ω : ℝ)|) = 0 := by
  unfold FiniteLaw.massOf
  refine Finset.sum_eq_zero fun ω hω => ?_
  rw [Finset.mem_filter] at hω
  have h1 := hT ω hω.1
  have h3 : (T : ℝ) < |(X ω : ℝ)| := hω.2
  rw [natAbsEq_30] at h3
  have h2 : T < (X ω).natAbs := by exact_mod_cast h3
  omega
/-- 将左端的期望写成右端的有限和。 -/ private theorem rangeEq_314 (μ : FiniteLaw Ω) (X : Ω → ℤ) (T : ℕ)
    (hT : ∀ ω ∈ μ.supp, (X ω).natAbs ≤ T) :
    μ.meanOf (fun ω => |(X ω : ℝ)|) = ∑ t ∈ range T, μ.massOf (fun ω => (t : ℝ) < |(X ω : ℝ)|) := by
  unfold FiniteLaw.meanOf FiniteLaw.massOf
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsetAux : (range T).filter (fun t : ℕ => (t : ℝ) < |(X ω : ℝ)|) = range (X ω).natAbs := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, natAbsEq_30, Nat.cast_lt]
    have := hT ω hω
    omega
  rw [hsetAux, Finset.card_range, natAbsEq_30, mul_comm]
/-- 由 sup 构造 maxAux_14。 -/ private def maxAux_14 (μ : FiniteLaw Ω) (X : Ω → ℤ) : ℕ := μ.supp.sup fun ω => (X ω).natAbs
/-- 证明 (X ω).natAbs ≤ maxAux_14 μ X。 -/ private theorem natAbsLeMax (μ : FiniteLaw Ω) (X : Ω → ℤ) {ω : Ω} (hω : ω ∈ μ.supp) :
    (X ω).natAbs ≤ maxAux_14 μ X :=
  Finset.le_sup (f := fun ω => (X ω).natAbs) hω
/-- 选取满足条件的自然数 T。 -/ theorem valueEqZero_494 (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (X : Ω₁ → ℤ) (Y : Ω₂ → ℤ) :
    ∃ T : ℕ, arithmeticOrder_4 μ₁ μ₂ X Y T = 0 := by
  refine ⟨maxAux_14 μ₁ X + maxAux_14 μ₂ Y, ?_⟩
  unfold arithmeticOrder_4
  rw [valueEqZero_1180 μ₁ X _ fun ω hω => (natAbsLeMax μ₁ X hω).trans (Nat.le_add_right _ _),
    valueEqZero_1180 μ₂ Y _ fun ω hω => (natAbsLeMax μ₂ Y hω).trans (Nat.le_add_left _ _), add_zero]
/-- 估计 ∑ t ∈ range (4 ^ n * R₁), u t 的上界。 -/ private theorem rangeLePow_32 (u g : ℕ → ℝ) (R₁ : ℕ) (hanti : Antitone u)
    (hu2 : ∀ t, u t ≤ 2) (hugImpl : ∀ t, u t ≤ g t) (hPowBound_78 : g R₁ ≤ 4)
    (decay : ∀ R, R₁ ≤ R → g (4 * R) ≤ g R / 8) (n : ℕ) :
    ∑ t ∈ range (4 ^ n * R₁), u t ≤ 26 * R₁ - 24 * R₁ / 2 ^ n := by
  have hg : ∀ n : ℕ, g (4 ^ n * R₁) ≤ 4 / 8 ^ n := by
    intro n
    induction n with
    | zero => simpa using hPowBound_78
    | succ n ih =>
      have hle : R₁ ≤ 4 ^ n * R₁ := Nat.le_mul_of_pos_left _ (by positivity)
      have h := decay _ hle
      rw [show 4 ^ (n + 1) * R₁ = 4 * (4 ^ n * R₁) by ring]
      calc g (4 * (4 ^ n * R₁)) ≤ g (4 ^ n * R₁) / 8 := h
        _ ≤ 4 / 8 ^ n / 8 := by linarith
        _ = 4 / 8 ^ (n + 1) := by rw [pow_succ]; field_simp
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, div_one]
    calc ∑ t ∈ range R₁, u t ≤ ∑ t ∈ range R₁, (2 : ℝ) := Finset.sum_le_sum fun t _ => hu2 t
      _ = 26 * R₁ - 24 * R₁ := by simp; ring
  | succ n ih =>
    have hmono : 4 ^ n * R₁ ≤ 4 ^ (n + 1) * R₁ :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
    rw [← Finset.sum_range_add_sum_Ico _ hmono]
    have hIcoEq_4 : ∑ t ∈ Ico (4 ^ n * R₁) (4 ^ (n + 1) * R₁), u t ≤ 12 * R₁ / 2 ^ n := by
      calc ∑ t ∈ Ico (4 ^ n * R₁) (4 ^ (n + 1) * R₁), u t
          ≤ ∑ t ∈ Ico (4 ^ n * R₁) (4 ^ (n + 1) * R₁), (4 / 8 ^ n : ℝ) :=
            Finset.sum_le_sum fun t ht =>
              (hanti (Finset.mem_Ico.mp ht).1).trans ((hugImpl _).trans (hg n))
        _ = 12 * R₁ / 2 ^ n := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hmono]
          have h8Aux : (8 : ℝ) ^ n = 4 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
          push_cast
          rw [h8Aux, pow_succ]
          field_simp
          ring
    have h2 : (24 : ℝ) * R₁ / 2 ^ (n + 1) = 12 * R₁ / 2 ^ n := by rw [pow_succ]; field_simp; ring
    have h3 : (24 : ℝ) * R₁ / 2 ^ n = 2 * (12 * R₁ / 2 ^ n) := by ring
    linarith
/-- 以 26 * R₁ 作为期望的上界。 -/ theorem addLeMul_26 (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ)
    (mu : Ω₂ → β) (h₁ : μ₁.IsProbability) (h₂ : μ₂.IsProbability) (R₁ : ℕ) (hR₁ : 1 ≤ R₁)
    (decay : ∀ R : ℕ, R₁ ≤ R → suppImage_2 μ₁ X lam (4 * R) + suppImage_2 μ₂ Y mu (4 * R) ≤
        (suppImage_2 μ₁ X lam R + suppImage_2 μ₂ Y mu R) / 8) :
    μ₁.meanOf (fun ω => |(X ω : ℝ)|) + μ₂.meanOf (fun ω => |(Y ω : ℝ)|) ≤ 26 * R₁ := by
  set T := maxAux_14 μ₁ X + maxAux_14 μ₂ Y
  have hX : ∀ ω ∈ μ₁.supp, (X ω).natAbs ≤ T := fun ω hω =>
    (natAbsLeMax μ₁ X hω).trans (Nat.le_add_right _ _)
  have hY : ∀ ω ∈ μ₂.supp, (Y ω).natAbs ≤ T := fun ω hω =>
    (natAbsLeMax μ₂ Y hω).trans (Nat.le_add_left _ _)
  set u : ℕ → ℝ := fun t => arithmeticOrder_4 μ₁ μ₂ X Y t with hu
  set g : ℕ → ℝ := fun R => suppImage_2 μ₁ X lam R + suppImage_2 μ₂ Y mu R with hg
  have hsum : μ₁.meanOf (fun ω => |(X ω : ℝ)|) + μ₂.meanOf (fun ω => |(Y ω : ℝ)|) = ∑ t ∈ range T, u t := by
    rw [rangeEq_314 μ₁ X T hX, rangeEq_314 μ₂ Y T hY, ← Finset.sum_add_distrib]
    rfl
  have hu0 : ∀ t, 0 ≤ u t := fun t => add_nonneg (valueNonneg_44 μ₁ h₁ _) (valueNonneg_44 μ₂ h₂ _)
  have hanti : Antitone u := by
    intro t t' htt'
    have hc : (t : ℝ) ≤ t' := by exact_mod_cast htt'
    exact add_le_add (unfoldMatrixLe μ₁ h₁ fun ω h => lt_of_le_of_lt hc h)
      (unfoldMatrixLe μ₂ h₂ fun ω h => lt_of_le_of_lt hc h)
  have honeA : ∀ (Ω : Type) (μ : FiniteLaw Ω), μ.IsProbability → ∀ E : Ω → Prop, μ.massOf E ≤ 1 := by
    intro Ω μ hμ E
    calc μ.massOf E ≤ μ.massOf (fun _ => True) := unfoldMatrixLe μ hμ fun _ _ => trivial
      _ = 1 := by unfold FiniteLaw.massOf; simpa using hμ.2
  have hu2 : ∀ t, u t ≤ 2 := fun t => by
    have := honeA _ μ₁ h₁ (fun ω => (t : ℝ) < |(X ω : ℝ)|)
    have := honeA _ μ₂ h₂ (fun ω => (t : ℝ) < |(Y ω : ℝ)|)
    simp only [hu, arithmeticOrder_4]
    linarith
  have hugImpl : ∀ t, u t ≤ g t := fun t =>
    (add_le_add) (suppImageBound_2 μ₁ h₁ X lam (Nat.cast_nonneg t))
      (suppImageBound_2 μ₂ h₂ Y mu (Nat.cast_nonneg t))
  have hPowBound_78 : g R₁ ≤ 4 := by
    have := suppImageBound_4 μ₁ h₁ X lam R₁
    have := suppImageBound_4 μ₂ h₂ Y mu R₁
    simp only [hg]
    linarith
  have hTendstoEqBy_2 : ∀ R, R₁ ≤ R → g (4 * R) ≤ g R / 8 := fun R hR => by
    have := decay R hR
    simp only [hg]
    push_cast
    exact this
  have hT : T ≤ 4 ^ T * R₁ :=
    (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans (Nat.le_mul_of_pos_right _ hR₁)
  have hmainA := rangeLePow_32 u g R₁ hanti hu2 hugImpl hPowBound_78 hTendstoEqBy_2 T
  have hsub : ∑ t ∈ range T, u t ≤ ∑ t ∈ range (4 ^ T * R₁), u t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hT) fun t _ _ => hu0 t
  have hpos : 0 ≤ (24 : ℝ) * R₁ / 2 ^ T := by positivity
  linarith
end Corollaries.SumProduct.MulLogNonposHttTheory
end
end

/- P.M58859 -/
section
noncomputable section
namespace Corollaries.SumProduct
open Finset Real
open scoped Classical
/-- 证明给定的对数界。 -/ private theorem logBound_639 (p κ S : ℝ) (hpk : p ≤ κ) (hκ : 0 < κ) (hLe_107 : κ ≤ 1 / 4)
    (hS : 0 ≤ S) :
    (1 - p) * -Real.log (1 - κ) + p * (Real.log 2 - Real.log κ) + Real.sqrt p * (S / 2) ≤
      κ * (1 - Real.log κ) + κ * Real.log 2 + Real.sqrt κ * S := by
  have hOneBd3 : 0 < 1 - κ := by linarith
  have hd : Real.log κ ≤ Real.log (1 - κ) := Real.log_le_log hκ (by linarith)
  have hLog3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hb : 1 - (1 - κ)⁻¹ ≤ Real.log (1 - κ) := Real.one_sub_inv_le_log_of_pos hOneBd3
  have he : (1 - κ) * (1 - (1 - κ)⁻¹) = -κ := by field_simp; ring
  have hb' : -κ ≤ (1 - κ) * Real.log (1 - κ) := he ▸ mul_le_mul_of_nonneg_left hb hOneBd3.le
  have hsq : Real.sqrt p * (S / 2) ≤ Real.sqrt κ * S := by
    have := Real.sqrt_le_sqrt hpk
    nlinarith [Real.sqrt_nonneg p, Real.sqrt_nonneg κ]
  have h1 := mul_le_mul_of_nonneg_right hpk (sub_nonneg.mpr hd)
  have h2 := mul_le_mul_of_nonneg_right hpk hLog3
  nlinarith
/-- 证明条件 MatrixCondCond_20。 -/ theorem sumNonneg_2 : MatrixCondCond_20 := by
  intro hframesAux κ hκ hLe_107 Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW hElim3
  have hμ : (μ₁.productLaw μ₂).IsProbability := FilterFilterNegMulLogTheory.mulNonnegMatrix h₁ h₂
  have hw₁ := h₁.1
  have hw₂ := h₂.1
  have hp₁ : ∀ E, 0 ≤ μ₁.massOf E := fun E => Finset.sum_nonneg fun ω _ => hw₁ ω
  have hp₂ : ∀ E, 0 ≤ μ₂.massOf E := fun E => Finset.sum_nonneg fun ω _ => hw₂ ω
  obtain ⟨m, hm⟩ := NeCommFilterFilterTheory.existsSupp (μ₁.productLaw μ₂) hμ (fun ω => x ω.1) W
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : G → Ω₁ → ℝ, ∀ a ω, R₁ a ω =
      μ₁.massOf (fun ω' => x ω' = a ∧ al ω' = al ω) / μ₁.massOf (fun ω' => al ω' = al ω) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : G → Ω₂ → ℝ, ∀ v ω, R₂ v ω =
      μ₂.massOf (fun ω' => y ω' = v ∧ be ω' = be ω) / μ₂.massOf (fun ω' => be ω' = be ω) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : G → Ω₁ × Ω₂ → ℝ, ∀ a ω, Q a ω =
      if a = m (W ω) then 1 - κ else κ * ((R₁ a ω.1 + R₂ (x ω.1 + y ω.2 - a) ω.2) / 2) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨i, hi⟩ : ∃ i : Ω₁ → ℝ, ∀ ω, i ω = Real.log (μ₁.massOf fun ω' => al ω' = al ω) -
      Real.log (μ₁.massOf fun ω' => x ω' = x ω ∧ al ω' = al ω) := ⟨_, fun _ => rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : Ω₂ → ℝ, ∀ ω, j ω = Real.log (μ₂.massOf fun ω' => be ω' = be ω) -
      Real.log (μ₂.massOf fun ω' => y ω' = y ω ∧ be ω' = be ω) := ⟨_, fun _ => rfl⟩
  have hDivNonnegEq_11 : ∀ a ω, 0 ≤ R₁ a ω := fun a ω => by rw [hR₁]; exact div_nonneg (hp₁ _) (hp₁ _)
  have hDivNonnegEq_8 : ∀ v ω, 0 ≤ R₂ v ω := fun v ω => by rw [hR₂]; exact div_nonneg (hp₂ _) (hp₂ _)
  have hpos₁ : ∀ ω ∈ μ₁.supp, 0 < μ₁.w ω → 0 < μ₁.massOf (fun ω' => x ω' = x ω ∧ al ω' = al ω) ∧
      μ₁.massOf (fun ω' => x ω' = x ω ∧ al ω' = al ω) ≤ μ₁.massOf (fun ω' => al ω' = al ω) := fun ω hω hw =>
    ⟨FilterFilterNegMulLogTheory.valuePos_129 μ₁ hw₁ hω hw ⟨rfl, rfl⟩, FilterFilterNegMulLogTheory.unfoldMatrixLe μ₁ hw₁ fun _ h => h.2⟩
  have hpos₂ : ∀ ω ∈ μ₂.supp, 0 < μ₂.w ω → 0 < μ₂.massOf (fun ω' => y ω' = y ω ∧ be ω' = be ω) ∧
      μ₂.massOf (fun ω' => y ω' = y ω ∧ be ω' = be ω) ≤ μ₂.massOf (fun ω' => be ω' = be ω) := fun ω hω hw =>
    ⟨FilterFilterNegMulLogTheory.valuePos_129 μ₂ hw₂ hω hw ⟨rfl, rfl⟩, FilterFilterNegMulLogTheory.unfoldMatrixLe μ₂ hw₂ fun _ h => h.2⟩
  have hValuePos_57 : ∀ ω ∈ (μ₁.productLaw μ₂).supp, 0 < (μ₁.productLaw μ₂).w ω →
      ω.1 ∈ μ₁.supp ∧ ω.2 ∈ μ₂.supp ∧ 0 < μ₁.w ω.1 ∧ 0 < μ₂.w ω.2 := by
    intro ω hω hw
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hω
    have hw' : 0 < μ₁.w ω.1 * μ₂.w ω.2 := hw
    refine ⟨h1, h2, lt_of_le_of_ne (hw₁ _) fun h => ?_, lt_of_le_of_ne (hw₂ _) fun h => ?_⟩
    · rw [← h, zero_mul] at hw'; exact lt_irrefl _ hw'
    · rw [← h, mul_zero] at hw'; exact lt_irrefl _ hw'
  have hi0Aux : ∀ ω ∈ μ₁.supp, 0 < μ₁.w ω → 0 ≤ i ω := fun ω hω hw => by
    obtain ⟨h1, h2⟩ := hpos₁ ω hω hw
    rw [hi]; exact sub_nonneg.mpr (Real.log_le_log h1 h2)
  have hj0 : ∀ ω ∈ μ₂.supp, 0 < μ₂.w ω → 0 ≤ j ω := fun ω hω hw => by
    obtain ⟨h1, h2⟩ := hpos₂ ω hω hw
    rw [hj]; exact sub_nonneg.mpr (Real.log_le_log h1 h2)
  have hG := FilterFilterNegMulLogTheory.suppBound_6 (μ₁.productLaw μ₂) (fun ω => x ω.1) W Q hμ ?hQ ?hnn ?hsum ?hpos
  case hQ =>
    intro ω hω ω' hSc4 hWe a
    have e := hW ω hω ω' hSc4 hWe
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3A⟩ := e
    rw [hQ, hQ, hR₁, hR₁, hR₂, hR₂, hWe, e1, e2, e3A]
  case hnn =>
    intro ω _ a
    rw [hQ]
    split_ifs
    · linarith
    · exact mul_nonneg hκ.le (div_nonneg (add_nonneg (hDivNonnegEq_11 _ _) (hDivNonnegEq_8 _ _)) two_pos.le)
  case hsum =>
    intro ω _
    set T := ((μ₁.productLaw μ₂).supp.filter fun ω' => W ω' = W ω).image fun ω => x ω.1
    have hS₁ : ∑ a ∈ T, R₁ a ω.1 ≤ 1 := by
      simp only [hR₁, ← Finset.sum_div]
      exact div_le_one_of_le₀ (FilterFilterNegMulLogTheory.rangeLeMul_3 μ₁ hw₁ x T _) (hp₁ _)
    have hS₂ : ∑ a ∈ T, R₂ (x ω.1 + y ω.2 - a) ω.2 ≤ 1 := by
      simp only [hR₂, ← Finset.sum_div]
      refine div_le_one_of_le₀ (le_trans (le_of_eq ?_) (FilterFilterNegMulLogTheory.rangeLeMul_3 μ₂ hw₂
        (fun ω' => x ω.1 + y ω.2 - y ω') T (fun ω' => be ω' = be ω.2))) (hp₂ _)
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold FiniteLaw.massOf
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ω'
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h, h1, h2⟩; exact ⟨h, by rw [h1]; abel, h2⟩
      · rintro ⟨h, h1, h2⟩; exact ⟨h, by rw [← h1]; abel, h2⟩
    calc ∑ a ∈ T, Q a ω ≤ ∑ a ∈ T, ((if a = m (W ω) then 1 - κ else 0) +
          κ * ((R₁ a ω.1 + R₂ (x ω.1 + y ω.2 - a) ω.2) / 2)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [hQ]
          split_ifs
          · have := mul_nonneg hκ.le (div_nonneg (add_nonneg (hDivNonnegEq_11 a ω.1)
              (hDivNonnegEq_8 (x ω.1 + y ω.2 - a) ω.2)) two_pos.le)
            linarith
          · simp
      _ = (∑ a ∈ T, if a = m (W ω) then 1 - κ else 0) +
          κ * ((∑ a ∈ T, R₁ a ω.1 + ∑ a ∈ T, R₂ (x ω.1 + y ω.2 - a) ω.2) / 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ (1 - κ) + κ * ((1 + 1) / 2) := by
          gcongr
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · linarith
      _ = 1 := by ring
  case hpos =>
    intro ω hω hw
    obtain ⟨m1, prodEqMul, w1A, w2A⟩ := hValuePos_57 ω hω hw
    rw [hQ]
    split_ifs
    · linarith
    · refine mul_pos hκ (div_pos (add_pos_of_pos_of_nonneg ?_ (hDivNonnegEq_8 _ _)) two_pos)
      obtain ⟨h1, h2⟩ := hpos₁ ω.1 m1 w1A
      rw [hR₁]; exact div_pos h1 (h1.trans_le h2)
  have hptAux : ∀ ω ∈ (μ₁.productLaw μ₂).supp, (μ₁.productLaw μ₂).w ω * -Real.log (Q (x ω.1) ω) ≤
      (μ₁.productLaw μ₂).w ω * (if x ω.1 ≠ m (W ω) then (Real.log 2 - Real.log κ) + min (i ω.1) (j ω.2)
        else -Real.log (1 - κ)) := by
    intro ω hω
    rcases (hμ.1 ω).eq_or_lt with h0 | hw
    · rw [← h0, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ hw.le
    obtain ⟨m1, prodEqMul, w1A, w2A⟩ := hValuePos_57 ω hω hw
    rw [hQ]
    by_cases hLamLeDegreeOf : x ω.1 = m (W ω)
    · simp only [hLamLeDegreeOf, ne_eq, not_true_eq_false, ↓reduceIte, le_refl]
    simp only [hLamLeDegreeOf, ne_eq, not_false_eq_true, ↓reduceIte, add_sub_cancel_left]
    obtain ⟨a1, a2⟩ := hpos₁ ω.1 m1 w1A
    obtain ⟨b1A, b2A⟩ := hpos₂ ω.2 prodEqMul w2A
    have hr1 : 0 < R₁ (x ω.1) ω.1 := by rw [hR₁]; exact div_pos a1 (a1.trans_le a2)
    have hr2Aux : 0 < R₂ (y ω.2) ω.2 := by rw [hR₂]; exact div_pos b1A (b1A.trans_le b2A)
    have l1 : Real.log (R₁ (x ω.1) ω.1) = -i ω.1 := by
      rw [hR₁, Real.log_div a1.ne' (a1.trans_le a2).ne', hi]; ring
    have l2A : Real.log (R₂ (y ω.2) ω.2) = -j ω.2 := by
      rw [hR₂, Real.log_div b1A.ne' (b1A.trans_le b2A).ne', hj]; ring
    have hsum := add_pos hr1 hr2Aux
    have diffExp : Real.log (κ * ((R₁ (x ω.1) ω.1 + R₂ (y ω.2) ω.2) / 2)) =
        Real.log κ + Real.log (R₁ (x ω.1) ω.1 + R₂ (y ω.2) ω.2) - Real.log 2 := by
      rw [Real.log_mul hκ.ne' (div_pos hsum two_pos).ne', Real.log_div hsum.ne' two_ne_zero]; ring
    have k1A := Real.log_le_log hr1 (le_add_of_nonneg_right hr2Aux.le)
    have k2A := Real.log_le_log hr2Aux (le_add_of_nonneg_left hr1.le)
    have : -Real.log (R₁ (x ω.1) ω.1 + R₂ (y ω.2) ω.2) ≤ min (i ω.1) (j ω.2) :=
      le_min (by linarith) (by linarith)
    rw [diffExp]; linarith
  set p := (μ₁.productLaw μ₂).massOf fun ω => x ω.1 ≠ m (W ω) with hSpanEq
  have hsplit : ∑ ω ∈ (μ₁.productLaw μ₂).supp, (μ₁.productLaw μ₂).w ω *
      (if x ω.1 ≠ m (W ω) then (Real.log 2 - Real.log κ) + min (i ω.1) (j ω.2) else -Real.log (1 - κ)) =
      (1 - p) * -Real.log (1 - κ) + p * (Real.log 2 - Real.log κ) +
        ∑ ω ∈ (μ₁.productLaw μ₂).supp, (μ₁.productLaw μ₂).w ω * (if x ω.1 ≠ m (W ω) then min (i ω.1) (j ω.2) else 0) := by
    have hp : p = ∑ ω ∈ (μ₁.productLaw μ₂).supp, if x ω.1 ≠ m (W ω) then (μ₁.productLaw μ₂).w ω else 0 := by
      simp only [hSpanEq, FiniteLaw.massOf, Finset.sum_filter]
    have e : ∀ ω, (μ₁.productLaw μ₂).w ω * (if x ω.1 ≠ m (W ω) then (Real.log 2 - Real.log κ) + min (i ω.1) (j ω.2)
        else -Real.log (1 - κ)) = -Real.log (1 - κ) * (μ₁.productLaw μ₂).w ω -
          -Real.log (1 - κ) * (if x ω.1 ≠ m (W ω) then (μ₁.productLaw μ₂).w ω else 0) +
        (Real.log 2 - Real.log κ) * (if x ω.1 ≠ m (W ω) then (μ₁.productLaw μ₂).w ω else 0) +
        (μ₁.productLaw μ₂).w ω * (if x ω.1 ≠ m (W ω) then min (i ω.1) (j ω.2) else 0) := by
      intro ω; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hμ.2, ← hp]
    ring
  have hCS := SumSqrtMulSqrtLeSumProductTheory.suppLeSqrt μ₁ μ₂ h₁ h₂ i j hi0Aux hj0 fun ω => x ω.1 ≠ m (W ω)
  have heiImpl : μ₁.meanOf i = μ₁.condEntropy x al := by
    rw [FilterFilterNegMulLogTheory.suppEq_5, FiniteLaw.meanOf]; exact Finset.sum_congr rfl fun ω _ => by rw [hi]
  have hej : μ₂.meanOf j = μ₂.condEntropy y be := by
    rw [FilterFilterNegMulLogTheory.suppEq_5, FiniteLaw.meanOf]; exact Finset.sum_congr rfl fun ω _ => by rw [hj]
  rw [heiImpl, hej, ← hSpanEq] at hCS
  have hS : 0 ≤ μ₁.condEntropy x al + μ₂.condEntropy y be :=
    (add_nonneg) (hframesAux μ₁ x al al h₁).1 (hframesAux μ₂ y be be h₂).1
  calc (μ₁.productLaw μ₂).condEntropy (fun ω => x ω.1) W
      ≤ ∑ ω ∈ (μ₁.productLaw μ₂).supp, (μ₁.productLaw μ₂).w ω * -Real.log (Q (x ω.1) ω) := hG
    _ ≤ _ := Finset.sum_le_sum hptAux
    _ = _ := hsplit
    _ ≤ (1 - p) * -Real.log (1 - κ) + p * (Real.log 2 - Real.log κ) +
        Real.sqrt p * ((μ₁.condEntropy x al + μ₂.condEntropy y be) / 2) := by
        gcongr
        convert hCS using 4
    _ ≤ _ := logBound_639 p κ _ (hm.trans hElim3) hκ hLe_107 hS
end Corollaries.SumProduct
end
end

/- P.M10633 -/
section
noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Real
/-- 以 ε / 2 * Real.exp (-21 / ε) 作为左端的上界。 -/ private lemma expBound_178 (ε : ℝ) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) :
    ε ^ 2 * Real.exp (-22 / ε) / 100 * (1 - Real.log (ε ^ 2 * Real.exp (-22 / ε) / 100)) +
        ε ^ 2 * Real.exp (-22 / ε) / 100 * Real.log 2 ≤ ε / 2 * Real.exp (-21 / ε) := by
  set κ : ℝ := ε ^ 2 * Real.exp (-22 / ε) / 100 with hκ
  have hexpAux : 0 < Real.exp (-22 / ε) := Real.exp_pos _
  have hLtOfLtOfLeEq_5 : 0 < κ := by positivity
  have hLogEq_87 : Real.log κ = 2 * Real.log ε + -22 / ε - Real.log 100 := by
    rw [hκ, Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) hexpAux.ne',
      Real.log_pow, Real.log_exp]
    push_cast
    ring
  have hLogEq_71 : 1 - ε⁻¹ ≤ Real.log ε := Real.one_sub_inv_le_log_of_pos hε
  have hmarkedImpl : Real.log 100 ≤ 7 * Real.log 2 := by
    have h7 : (7 : ℝ) * Real.log 2 = Real.log (2 ^ 7) := by
      rw [Real.log_pow]
      norm_num
    rw [h7]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h2 := Real.log_two_lt_d9
  have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hSubMemPow
  have hbound : 1 - Real.log κ + Real.log 2 ≤ 31 * ε⁻¹ := by
    rw [hLogEq_87]
    have : (-22 : ℝ) / ε = -22 * ε⁻¹ := by ring
    rw [this]
    nlinarith
  have hmono : Real.exp (-22 / ε) ≤ Real.exp (-21 / ε) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by norm_num) hε.le)
  have heq : κ * (31 * ε⁻¹) = 31 / 100 * ε * Real.exp (-22 / ε) := by
    rw [hκ]
    field_simp
  calc κ * (1 - Real.log κ) + κ * Real.log 2 = κ * (1 - Real.log κ + Real.log 2) := by ring
    _ ≤ κ * (31 * ε⁻¹) := mul_le_mul_of_nonneg_left hbound hLtOfLtOfLeEq_5.le
    _ = 31 / 100 * ε * Real.exp (-22 / ε) := heq
    _ ≤ ε / 2 * Real.exp (-21 / ε) := by nlinarith [Real.exp_pos (-21 / ε)]
/-- 证明条件 EntropyContraction。 -/ theorem expAux_141 (ε : ℝ) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) :
    EntropyContraction ε (ε ^ 2 * Real.exp (-22 / ε) / 100) := by
  have argument2 : SmallEntropyContraction := hmonoAux suppEqRefin
  have cardCond_62 : FiberCollisionBound := sumNonneg_2 suppEqRefin
  unfold EntropyContraction
  set κ : ℝ := ε ^ 2 * Real.exp (-22 / ε) / 100 with hκ
  have hexpAux : 0 < Real.exp (-22 / ε) := Real.exp_pos _
  have hWithZeroEq : Real.exp (-22 / ε) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 < 22 / ε := by positivity
    rw [neg_div]
    linarith)
  have hLtOfLtOfLeEq_5 : 0 < κ := by positivity
  have hPowEqBy_598 : κ ≤ ε ^ 2 / 100 := by
    rw [hκ]
    nlinarith [sq_nonneg ε]
  have hLe_107 : κ ≤ 1 / 4 := by nlinarith
  have hNNRealEqBy : Real.sqrt κ ≤ ε / 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  intro Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW hElim3
  by_cases hH : μ₁.condEntropy x al + μ₂.condEntropy y be < Real.exp (-21 / ε)
  · exact argument2 ε hε hSubMemPow μ₁ μ₂ x al y be W h₁ h₂ hW hH
  · push Not at hH
    have hL := cardCond_62 κ hLtOfLtOfLeEq_5 hLe_107 μ₁ μ₂ x al y be W h₁ h₂ hW hElim3
    have hT : κ * (1 - Real.log κ) + κ * Real.log 2 ≤ ε / 2 * Real.exp (-21 / ε) :=
      expBound_178 ε hε hSubMemPow
    have realAux_46 : 0 ≤ μ₁.condEntropy x al + μ₂.condEntropy y be := le_trans (Real.exp_pos _).le hH
    have hS : Real.sqrt κ * (μ₁.condEntropy x al + μ₂.condEntropy y be) ≤
        ε / 2 * (μ₁.condEntropy x al + μ₂.condEntropy y be) :=
      mul_le_mul_of_nonneg_right hNNRealEqBy realAux_46
    have hE : ε / 2 * Real.exp (-21 / ε) ≤ ε / 2 * (μ₁.condEntropy x al + μ₂.condEntropy y be) :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    linarith
/-- 证明条件 EntropyContraction ε κ'。 -/ theorem matrixCond_79 {ε κ κ' : ℝ} (h : EntropyContraction ε κ) (hκ : κ' ≤ κ) : EntropyContraction ε κ' := by
  intro Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW hElim3
  exact h μ₁ μ₂ x al y be W h₁ h₂ hW (hElim3.trans hκ)
/-- 估计 1 / (2 : ℝ) ^ (50 * s) 的上界。 -/ theorem powLeExp_33 (s : ℕ) (ε : ℝ) (hSubMemPow : ε ≤ 1) (hPowStrictBound_2 : 1 ≤ ε * s) :
    1 / (2 : ℝ) ^ (50 * s) ≤ ε ^ 2 * Real.exp (-22 / ε) / 100 := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hε0 : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hs1 : (1 : ℝ) ≤ s := by nlinarith
  have hinv : 1 / (s : ℝ) ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith
  have hl2Aux := Real.log_two_gt_d9
  have hexpAux : 1 / (2 : ℝ) ^ (32 * s) ≤ Real.exp (-22 / ε) := by
    have e : (1 : ℝ) / 2 ^ (32 * s) = Real.exp (-(((32 * s : ℕ) : ℝ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
    rw [e, Real.exp_le_exp]
    have h1 : 1 / ε ≤ s := by rw [div_le_iff₀ hε0]; linarith
    have h2 : -22 / ε = -22 * (1 / ε) := by ring
    rw [h2]
    push_cast
    nlinarith
  have hnatImpl : 100 * s ^ 2 ≤ 2 ^ (18 * s) := by
    have h1 : s ^ 2 ≤ 2 ^ (2 * s) := by
      rw [pow_mul', pow_two, pow_two]
      exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    have hExp : 1 ≤ s := by exact_mod_cast hs1
    calc 100 * s ^ 2 ≤ 2 ^ 7 * 2 ^ (2 * s) := Nat.mul_le_mul (by norm_num) h1
      _ = 2 ^ (7 + 2 * s) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (18 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hRealEqTrue : 100 * (s : ℝ) ^ 2 ≤ 2 ^ (18 * s) := by exact_mod_cast hnatImpl
  have hsq : 1 / (s : ℝ) ^ 2 ≤ ε ^ 2 := by
    rw [← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) hinv 2
  calc 1 / (2 : ℝ) ^ (50 * s) = 1 / (2 ^ (18 * s) * 2 ^ (32 * s)) := by
        rw [← pow_add]; ring_nf
    _ ≤ 1 / (100 * (s : ℝ) ^ 2 * 2 ^ (32 * s)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hRealEqTrue (by positivity))
    _ = 1 / (s : ℝ) ^ 2 * (1 / 2 ^ (32 * s)) / 100 := by field_simp
    _ ≤ ε ^ 2 * Real.exp (-22 / ε) / 100 := by gcongr
/-- 以 2^(-50s) 作为概率上界，得到所需的条件熵估计。 -/ theorem entropyDecay : EntropyDecay := by
  intro s ε hSubMemPow hPowStrictBound_2
  have hε0 : 0 < ε := by
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  exact @matrixCond_79 ε _ _ (expAux_141 ε hε0 hSubMemPow) (powLeExp_33 s ε hSubMemPow hPowStrictBound_2)
end Corollaries.SumProduct.ExplicitConstantsForm
end
end

/- P.M13717 -/
section
noncomputable section
namespace Corollaries.SumProduct.CuspFormENNRealCond
open Finset Real SuppLamTheory SumPropSumProductRightTheory
open scoped Classical
variable {Ω Ω₁ Ω₂ α β γ δ : Type}
/-- 证明 μ.massOf E 非负。 -/ private lemma valueNonneg_44 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (E : Ω → Prop) : 0 ≤ μ.massOf E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω
/-- 证明 μ.massOf E ≤ μ.massOf F。 -/ private lemma unfoldMatrixLe_2 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.massOf E ≤ μ.massOf F := by
  unfold FiniteLaw.massOf
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)
/-- 证明 μ.massOf G ≤ μ.massOf E + μ.massOf F。 -/ private lemma addBound_91 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) {E F G : Ω → Prop} (h : ∀ ω, G ω → E ω ∨ F ω) :
    μ.massOf G ≤ μ.massOf E + μ.massOf F := by
  rw [← ConcaveOnIdConcaveOnTheory.addEq_137 μ E G]
  exact add_le_add (unfoldMatrixLe_2 μ hμ fun ω h' => h'.1)
    (unfoldMatrixLe_2 μ hμ fun ω h' => (h ω h'.2).resolve_left h'.1)
/-- 证明 μ.massOf E = 1。 -/ private lemma oneEq_134 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (E : Ω → Prop) (h : μ.massOf (fun ω => ¬ E ω) ≤ 0) :
    μ.massOf E = 1 := by
  have h0 : 0 ≤ μ.massOf (fun ω => ¬ E ω) := valueNonneg_44 μ hμ _
  have hs : μ.massOf E + μ.massOf (fun ω => ¬ E ω) = 1 := by
    unfold FiniteLaw.massOf
    rw [Finset.sum_filter_add_sum_filter_not]
    exact hμ.2
  linarith
/-- 以 μ.condEntropy B c 作为左端的上界。 -/ private lemma suppBound_4 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (Z : Ω → ℤ) (c : Ω → δ)
    (hLamEq_15 : ∀ l, 2 * μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) ≤ μ.massOf fun ω => c ω = l)
    {B E : Ω → Prop} (hB : ∀ ω, B ω → 0 < Z ω) (hE : ∀ ω, E ω → B ω) :
    (∑ l ∈ μ.supp.image c, μ.massOf (fun ω => c ω = l) *
      logAux_22 (μ.massOf (fun ω => c ω = l ∧ E ω) / μ.massOf (fun ω => c ω = l))) / 2 ≤ μ.condEntropy B c := by
  refine le_trans ?_ (ConcaveOnIdConcaveOnTheory.suppBound_2 μ hμ B c fun l =>
    le_trans (mul_le_mul_of_nonneg_left (unfoldMatrixLe_2 μ hμ fun ω h => ⟨h.2, hB ω h.1⟩) (by norm_num)) (hLamEq_15 l))
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro l _
  have hm := valueNonneg_44 μ hμ (fun ω => c ω = l)
  apply mul_le_mul_of_nonneg_left _ hm
  apply ConcaveOnIdConcaveOnTheory.logBound_95
  · exact div_nonneg (valueNonneg_44 μ hμ _) hm
  · exact div_le_div_of_nonneg_right (unfoldMatrixLe_2 μ hμ fun ω h => ⟨hE ω h.2, h.1⟩) hm
  · exact div_le_one_of_le₀ (unfoldMatrixLe_2 μ hμ fun ω h => h.2) hm
/-- 限制 suppImage μ Z c (4 * R) 的上界。 -/ def MatrixCond_46 (ε θ : ℝ) : Prop :=
  ∀ {Ω δ γ : Type} (μ : FiniteLaw Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.IsProbability →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.massOf (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.massOf (fun ω => A (c ω) (Z ω)) * μ.massOf (fun ω => B (V ω))) →
    μ.Determines W (fun ω => (c ω, Z ω + V ω)) →
    (∀ l, 2 * μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) ≤ μ.massOf fun ω => c ω = l) →
    (∀ ρ : ℝ, 0 < ρ → μ.condEntropy (fun ω => ρ < (Z ω : ℝ)) c = 0 ∨
      ε * μ.condEntropy (fun ω => ρ < (Z ω : ℝ)) c < μ.condEntropy (fun ω => ρ < (Z ω : ℝ)) W) →
    ∀ r R : ℕ, 1 ≤ R → (r : ℝ) ≤ θ * R → μ.massOf (fun ω => V ω < -(r : ℤ)) ≤ θ →
      μ.massOf (fun ω => (r : ℤ) < V ω) ≤ θ →
    suppImage μ Z c (4 * R) ≤ (suppImage μ Z c R + μ.massOf (fun ω => (R : ℤ) < V ω)) / 32
/-- 限制 suppImage μ Z c 0 的上界。 -/ def MatrixCond_60 (ε θ : ℝ) : Prop :=
  ∀ {Ω δ γ : Type} (μ : FiniteLaw Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.IsProbability →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.massOf (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.massOf (fun ω => A (c ω) (Z ω)) * μ.massOf (fun ω => B (V ω))) →
    μ.Determines W (fun ω => (c ω, Z ω + V ω)) →
    (∀ l, 2 * μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) ≤ μ.massOf fun ω => c ω = l) →
    (∀ ρ : ℝ, 0 < ρ → μ.condEntropy (fun ω => ρ < (Z ω : ℝ)) c = 0 ∨
      ε * μ.condEntropy (fun ω => ρ < (Z ω : ℝ)) c < μ.condEntropy (fun ω => ρ < (Z ω : ℝ)) W) →
    μ.massOf (fun ω => V ω < 0) ≤ θ → μ.massOf (fun ω => 0 < V ω) ≤ θ →
    suppImage μ Z c 0 ≤ (suppImage μ Z c 0 + μ.massOf (fun ω => 0 < V ω)) / 32
/-- 选取 θ 使 0 < θ。 -/ theorem matrixCondPos (bGt : EntropyRules) (ε : ℝ) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ MatrixCond_46 ε θ := by
  obtain ⟨θ, hθ, hLe_81, hS⟩ := LogNonposSuppTheory.rangeBound_38 bGt ε hε hSubMemPow
  refine ⟨θ, hθ, hLe_81, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind hdetAux hLamEq_15 hnc r R hR hrR hneg hpos
  set T := suppImage μ Z c (4 * R) with hSubmatrixSucc
  set A := suppImage μ Z c R with toFinsetAux_2
  set w := μ.massOf (fun ω => (R : ℤ) < V ω) with algebraMapAux_188
  have hA : 0 ≤ A := suppImageNonneg μ hμ Z c R
  have hw : 0 ≤ w := valueNonneg_44 μ hμ _
  by_contra hlt
  rw [not_le] at hlt
  have hT : 0 < T := lt_of_le_of_lt (by positivity) hlt
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have pr33 : ∀ j ∈ range R,
      ε * T / 2 < μ.condEntropy (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ R := by exact_mod_cast Finset.mem_range.mp hj
    have hρ : (0 : ℝ) < ((2 * R + j : ℕ) : ℝ) + 1 / 2 := by positivity
    have hlowAux : T / 2 ≤ μ.condEntropy (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) c :=
      suppBound_4 μ hμ Z c hLamEq_15 (E := fun ω => ((4 * R : ℝ)) < (Z ω : ℝ))
        (fun ω h => by
          have : (0 : ℝ) < Z ω := lt_trans hρ h
          exact_mod_cast this)
        (fun ω h => by
          have : ((2 * R + j : ℕ) : ℝ) + 1 / 2 ≤ 4 * R := by push_cast; linarith
          exact lt_of_le_of_lt this h)
    rcases hnc _ hρ with h0 | h1
    · linarith
    · have : ε * (T / 2) ≤ ε * μ.condEntropy (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) c :=
        mul_le_mul_of_nonneg_left hlowAux hε.le
      linarith
  have hsum : ∑ j ∈ range R, μ.condEntropy (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤
      R * (3 * ε / 256 * (A + w) + ε * T / 16) :=
    hS μ Z V c W hμ hind hdetAux r R hR hrR hneg hpos (ε * T / 16) (by positivity)
  have hlowerA := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) pr33
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlowerA
  have h32 : 3 * ε / 256 * (A + w) ≤ 3 * ε / 256 * (32 * T) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hupAux : (R : ℝ) * (3 * ε / 256 * (A + w) + ε * T / 16) ≤ R * (7 * (ε * T) / 16) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have injectivePos_2 : 0 < (R : ℝ) * (ε * T) := by positivity
  nlinarith
/-- 选取 θ 使 0 < θ。 -/ theorem matrixCondPos_2 (bGt : EntropyRules) (ε : ℝ) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ MatrixCond_60 ε θ := by
  obtain ⟨θ, hθ, hLe_81, hS⟩ := SumPropEqIffIffTheory_2.suppPos bGt ε hε hSubMemPow
  refine ⟨θ, hθ, hLe_81, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind hdetAux hLamEq_15 hnc hneg hpos
  set T := suppImage μ Z c 0 with hSubmatrixSucc
  set w := μ.massOf (fun ω => 0 < V ω) with algebraMapAux_188
  have hA : 0 ≤ T := suppImageNonneg μ hμ Z c 0
  have hw : 0 ≤ w := valueNonneg_44 μ hμ _
  by_contra hlt
  rw [not_le] at hlt
  have hT : 0 < T := lt_of_le_of_lt (by positivity) hlt
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have hlowAux : T / 2 ≤ μ.condEntropy (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) c :=
    suppBound_4 μ hμ Z c hLamEq_15 (E := fun ω => (0 : ℝ) < (Z ω : ℝ))
      (fun ω h => by
        have : (0 : ℝ) < Z ω := lt_trans hρ h
        exact_mod_cast this)
      (fun ω h => by
        have h1 : (0 : ℤ) < Z ω := by exact_mod_cast h
        have : (1 : ℝ) ≤ Z ω := by exact_mod_cast h1
        linarith)
  have pr33 : ε * T / 2 < μ.condEntropy (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) W := by
    rcases hnc _ hρ with h0 | h1
    · linarith
    · have : ε * (T / 2) ≤ ε * μ.condEntropy (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) c :=
        mul_le_mul_of_nonneg_left hlowAux hε.le
      linarith
  have hValIff : (∑ l ∈ μ.supp.image c, μ.massOf (fun ω => c ω = l) *
      logAux_22 (μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) / μ.massOf (fun ω => c ω = l))) = T := by
    rw [hSubmatrixSucc]
    unfold suppImage
    simp only [Int.cast_pos]
  have hupAux := hS μ Z V c W hμ hind hdetAux hneg hpos (ε * T / 16) (by positivity)
  rw [hValIff] at hupAux
  have h32 : 3 * ε / 256 * (T + w) ≤ 3 * ε / 256 * (32 * T) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have injectivePos_2 : 0 < ε * T := by positivity
  linarith
/-- 证明 (t : ℝ) < |(z : ℝ)|。 -/ private lemma ltAbsLt {s z t : ℤ} (hs : s = 1 ∨ s = -1) (h : t < s * z ∨ s * z < -t) :
    (t : ℝ) < |(z : ℝ)| := by
  have h' : t < z ∨ t < -z := by rcases hs with rfl | rfl <;> rcases h with h | h <;> omega
  rw [lt_abs]
  rcases h' with h' | h'
  · left; exact_mod_cast h'
  · right; exact_mod_cast h'
/-- 给出 suppImage_2 μ X lam t 的等价表达式。 -/ private lemma suppImageEqLam (μ : FiniteLaw Ω) (X : Ω → ℤ) (lam : Ω → α) (t : ℝ) :
    suppImage_2 μ X lam t =
      suppImage μ (fun ω => 1 * X ω) lam t + suppImage μ (fun ω => -1 * X ω) lam t := by
  unfold suppImage_2
  rw [Finset.sum_pair (by norm_num)]
  rfl
/-- 证明关于积的条件。 -/ private lemma mulBoundAux_147 (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (h₁ : μ₁.IsProbability) (h₂ : μ₂.IsProbability) (X : Ω₁ → ℤ)
    (Y : Ω₂ → ℤ) (s : ℤ) (hs : s = 1 ∨ s = -1) (t : ℤ) :
    ((μ₁.productLaw μ₂).massOf (fun ω => s * X ω.1 < -t) ≤ arithmeticOrder_4 μ₁ μ₂ X Y t ∧
      (μ₁.productLaw μ₂).massOf (fun ω => t < s * X ω.1) ≤ arithmeticOrder_4 μ₁ μ₂ X Y t) ∧
    ((μ₁.productLaw μ₂).massOf (fun ω => s * Y ω.2 < -t) ≤ arithmeticOrder_4 μ₁ μ₂ X Y t ∧
      (μ₁.productLaw μ₂).massOf (fun ω => t < s * Y ω.2) ≤ arithmeticOrder_4 μ₁ μ₂ X Y t) := by
  rw [IndepMultiply.mulEqAndTrueGt μ₁ μ₂ h₂ (fun x => s * X x < -t), IndepMultiply.mulEqAndTrueGt μ₁ μ₂ h₂ (fun x => t < s * X x),
    IndepMultiply.mulEqTrueAndGt μ₁ μ₂ h₁ (fun y => s * Y y < -t), IndepMultiply.mulEqTrueAndGt μ₁ μ₂ h₁ (fun y => t < s * Y y)]
  have a₁ := valueNonneg_44 μ₁ h₁ (fun x => (t : ℝ) < |(X x : ℝ)|)
  have a₂ := valueNonneg_44 μ₂ h₂ (fun y => (t : ℝ) < |(Y y : ℝ)|)
  have x₁ := unfoldMatrixLe_2 μ₁ h₁ (E := fun x => s * X x < -t) (F := fun x => (t : ℝ) < |(X x : ℝ)|)
    fun x h => ltAbsLt hs (Or.inr h)
  have x₂ := unfoldMatrixLe_2 μ₁ h₁ (E := fun x => t < s * X x) (F := fun x => (t : ℝ) < |(X x : ℝ)|)
    fun x h => ltAbsLt hs (Or.inl h)
  have y₁ := unfoldMatrixLe_2 μ₂ h₂ (E := fun y => s * Y y < -t) (F := fun y => (t : ℝ) < |(Y y : ℝ)|)
    fun y h => ltAbsLt hs (Or.inr h)
  have y₂ := unfoldMatrixLe_2 μ₂ h₂ (E := fun y => t < s * Y y) (F := fun y => (t : ℝ) < |(Y y : ℝ)|)
    fun y h => ltAbsLt hs (Or.inl h)
  unfold arithmeticOrder_4
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
/-- 证明所列各项条件熵条件。 -/ private lemma lamEqMul_2 (ε : ℝ) (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ)
    (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : LamCond_10 ε μ₁ μ₂ X lam Y mu W) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (∀ (A : α → ℤ → Prop) (B : ℤ → Prop),
      (μ₁.productLaw μ₂).massOf (fun ω => A (lam ω.1) (s * X ω.1) ∧ B (s * Y ω.2)) =
        (μ₁.productLaw μ₂).massOf (fun ω => A (lam ω.1) (s * X ω.1)) * (μ₁.productLaw μ₂).massOf (fun ω => B (s * Y ω.2))) ∧
    (μ₁.productLaw μ₂).Determines W (fun ω => (lam ω.1, s * X ω.1 + s * Y ω.2)) ∧
    (∀ l, 2 * (μ₁.productLaw μ₂).massOf (fun ω => lam ω.1 = l ∧ 0 < s * X ω.1) ≤
      (μ₁.productLaw μ₂).massOf fun ω => lam ω.1 = l) ∧
    (∀ ρ : ℝ, 0 < ρ → (μ₁.productLaw μ₂).condEntropy (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) (fun ω => lam ω.1) = 0 ∨
      ε * (μ₁.productLaw μ₂).condEntropy (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) (fun ω => lam ω.1) <
        (μ₁.productLaw μ₂).condEntropy (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) := by
  obtain ⟨h₁, h₂, hm₁, -, hW, hn₁, -⟩ := H
  refine ⟨fun A B => ?_, fun ω hω ω' hSc4 h => ?_, fun l => ?_, fun ρ hρ => ?_⟩
  · rw [IndepMultiply.mulEq_438 μ₁ μ₂ (fun x => A (lam x) (s * X x)) (fun y => B (s * Y y)),
      IndepMultiply.mulEqAndTrueGt μ₁ μ₂ h₂ (fun x => A (lam x) (s * X x)),
      IndepMultiply.mulEqTrueAndGt μ₁ μ₂ h₁ (fun y => B (s * Y y))]
  · have := hW ω hω ω' hSc4 h
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.1, by linear_combination s * this.2.2⟩
  · rw [IndepMultiply.mulEqAndTrueGt μ₁ μ₂ h₂ (fun x => lam x = l ∧ 0 < s * X x),
      IndepMultiply.mulEqAndTrueGt μ₁ μ₂ h₂ (fun x => lam x = l)]
    exact hm₁ l s hs
  · rw [IndepMultiply.unfoldMatrixGt_6 μ₁ μ₂ h₂ (fun x => ρ < ((s * X x : ℤ) : ℝ)) lam]
    exact hn₁ s ρ hs hρ
/-- 证明所列各项条件熵条件。 -/ private lemma mulEq_644 (ε : ℝ) (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ)
    (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : LamCond_10 ε μ₁ μ₂ X lam Y mu W) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (∀ (A : β → ℤ → Prop) (B : ℤ → Prop),
      (μ₁.productLaw μ₂).massOf (fun ω => A (mu ω.2) (s * Y ω.2) ∧ B (s * X ω.1)) =
        (μ₁.productLaw μ₂).massOf (fun ω => A (mu ω.2) (s * Y ω.2)) * (μ₁.productLaw μ₂).massOf (fun ω => B (s * X ω.1))) ∧
    (μ₁.productLaw μ₂).Determines W (fun ω => (mu ω.2, s * Y ω.2 + s * X ω.1)) ∧
    (∀ l, 2 * (μ₁.productLaw μ₂).massOf (fun ω => mu ω.2 = l ∧ 0 < s * Y ω.2) ≤
      (μ₁.productLaw μ₂).massOf fun ω => mu ω.2 = l) ∧
    (∀ ρ : ℝ, 0 < ρ → (μ₁.productLaw μ₂).condEntropy (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) (fun ω => mu ω.2) = 0 ∨
      ε * (μ₁.productLaw μ₂).condEntropy (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) (fun ω => mu ω.2) <
        (μ₁.productLaw μ₂).condEntropy (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W) := by
  obtain ⟨h₁, h₂, -, hm₂, hW, -, hn₂⟩ := H
  refine ⟨fun A B => ?_, fun ω hω ω' hSc4 h => ?_, fun l => ?_, fun ρ hρ => ?_⟩
  · have e : (fun ω : Ω₁ × Ω₂ => A (mu ω.2) (s * Y ω.2) ∧ B (s * X ω.1)) =
        fun ω => B (s * X ω.1) ∧ A (mu ω.2) (s * Y ω.2) := funext fun ω => propext and_comm
    rw [e, IndepMultiply.mulEq_438 μ₁ μ₂ (fun x => B (s * X x)) (fun y => A (mu y) (s * Y y)),
      IndepMultiply.mulEqAndTrueGt μ₁ μ₂ h₂ (fun x => B (s * X x)),
      IndepMultiply.mulEqTrueAndGt μ₁ μ₂ h₁ (fun y => A (mu y) (s * Y y)), mul_comm]
  · have := hW ω hω ω' hSc4 h
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.2.1, by linear_combination s * this.2.2⟩
  · rw [IndepMultiply.mulEqTrueAndGt μ₁ μ₂ h₁ (fun y => mu y = l ∧ 0 < s * Y y),
      IndepMultiply.mulEqTrueAndGt μ₁ μ₂ h₁ (fun y => mu y = l)]
    exact hm₂ l s hs
  · rw [IndepMultiply.unfoldMatrixGt_4 μ₁ μ₂ h₁ (fun y => ρ < ((s * Y y : ℤ) : ℝ)) mu]
    exact hn₂ s ρ hs hρ
/-- 证明给定的积界。 -/ private lemma lamBound_44 {ε θ : ℝ} (hD : MatrixCond_46 ε θ) (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : LamCond_10 ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (r R : ℕ) (hR : 1 ≤ R) (hrR : (r : ℝ) ≤ θ * R) (ht : arithmeticOrder_4 μ₁ μ₂ X Y r ≤ θ) :
    suppImage μ₁ (fun x => s * X x) lam (4 * R) ≤
      (suppImage μ₁ (fun x => s * X x) lam R + suppImage μ₂ (fun y => s * Y y) mu R) / 32 := by
  obtain ⟨i, d, m, n⟩ := lamEqMul_2 ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨-, hneg, hpos⟩ := mulBoundAux_147 μ₁ μ₂ h₁ h₂ X Y s hs r
  rw [Int.cast_natCast] at hneg hpos
  have key := hD (μ₁.productLaw μ₂) (fun ω => s * X ω.1) (fun ω => s * Y ω.2) (fun ω => lam ω.1) W
    (IndepMultiply.mulNonnegMatrix μ₁ μ₂ h₁ h₂) i d m n r R hR hrR (hneg.trans ht) (hpos.trans ht)
  rw [IndepMultiply.lamEq_25 μ₁ μ₂ h₂ (fun x => s * X x) lam,
    IndepMultiply.lamEq_25 μ₁ μ₂ h₂ (fun x => s * X x) lam,
    IndepMultiply.mulEqTrueAndGt μ₁ μ₂ h₁ (fun y => (R : ℤ) < s * Y y)] at key
  have w₁ : μ₂.massOf (fun y => (R : ℤ) < s * Y y) ≤ μ₂.massOf (fun y => (R : ℝ) < ((s * Y y : ℤ) : ℝ)) :=
    unfoldMatrixLe_2 μ₂ h₂ fun y h => by exact_mod_cast h
  have w₂ := IndepMultiply.lamBound_37 μ₂ h₂ (fun y => s * Y y) mu R
  linarith
/-- 证明给定的积界。 -/ private lemma mulLeLam_8 {ε θ : ℝ} (hD : MatrixCond_46 ε θ) (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : LamCond_10 ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (r R : ℕ) (hR : 1 ≤ R) (hrR : (r : ℝ) ≤ θ * R) (ht : arithmeticOrder_4 μ₁ μ₂ X Y r ≤ θ) :
    suppImage μ₂ (fun y => s * Y y) mu (4 * R) ≤
      (suppImage μ₂ (fun y => s * Y y) mu R + suppImage μ₁ (fun x => s * X x) lam R) / 32 := by
  obtain ⟨i, d, m, n⟩ := mulEq_644 ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨⟨hneg, hpos⟩, -⟩ := mulBoundAux_147 μ₁ μ₂ h₁ h₂ X Y s hs r
  rw [Int.cast_natCast] at hneg hpos
  have key := hD (μ₁.productLaw μ₂) (fun ω => s * Y ω.2) (fun ω => s * X ω.1) (fun ω => mu ω.2) W
    (IndepMultiply.mulNonnegMatrix μ₁ μ₂ h₁ h₂) i d m n r R hR hrR (hneg.trans ht) (hpos.trans ht)
  rw [IndepMultiply.lamEq_27 μ₁ μ₂ h₁ (fun y => s * Y y) mu,
    IndepMultiply.lamEq_27 μ₁ μ₂ h₁ (fun y => s * Y y) mu,
    IndepMultiply.mulEqAndTrueGt μ₁ μ₂ h₂ (fun x => (R : ℤ) < s * X x)] at key
  have w₁ : μ₁.massOf (fun x => (R : ℤ) < s * X x) ≤ μ₁.massOf (fun x => (R : ℝ) < ((s * X x : ℤ) : ℝ)) :=
    unfoldMatrixLe_2 μ₁ h₁ fun x h => by exact_mod_cast h
  have w₂ := IndepMultiply.lamBound_37 μ₁ h₁ (fun x => s * X x) lam R
  linarith
/-- 证明给定的积界。 -/ private lemma lamBound_38 {ε θ : ℝ} (hZImpl : MatrixCond_60 ε θ) (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : LamCond_10 ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (ht : arithmeticOrder_4 μ₁ μ₂ X Y 0 ≤ θ) :
    suppImage μ₁ (fun x => s * X x) lam 0 ≤
      (suppImage μ₁ (fun x => s * X x) lam 0 + suppImage μ₂ (fun y => s * Y y) mu 0) / 32 := by
  obtain ⟨i, d, m, n⟩ := lamEqMul_2 ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨-, hneg, hpos⟩ := mulBoundAux_147 μ₁ μ₂ h₁ h₂ X Y s hs 0
  simp only [Int.cast_zero, neg_zero] at hneg hpos
  have key := hZImpl (μ₁.productLaw μ₂) (fun ω => s * X ω.1) (fun ω => s * Y ω.2) (fun ω => lam ω.1) W
    (IndepMultiply.mulNonnegMatrix μ₁ μ₂ h₁ h₂) i d m n (hneg.trans ht) (hpos.trans ht)
  rw [IndepMultiply.lamEq_25 μ₁ μ₂ h₂ (fun x => s * X x) lam,
    IndepMultiply.mulEqTrueAndGt μ₁ μ₂ h₁ (fun y => 0 < s * Y y)] at key
  have w₁ : μ₂.massOf (fun y => 0 < s * Y y) ≤ μ₂.massOf (fun y => (0 : ℝ) < ((s * Y y : ℤ) : ℝ)) :=
    unfoldMatrixLe_2 μ₂ h₂ fun y h => by exact_mod_cast h
  have w₂ := IndepMultiply.lamBound_37 μ₂ h₂ (fun y => s * Y y) mu 0
  linarith
/-- 证明给定的积界。 -/ private lemma mulLeLam_6 {ε θ : ℝ} (hZImpl : MatrixCond_60 ε θ) (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : LamCond_10 ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (ht : arithmeticOrder_4 μ₁ μ₂ X Y 0 ≤ θ) :
    suppImage μ₂ (fun y => s * Y y) mu 0 ≤
      (suppImage μ₂ (fun y => s * Y y) mu 0 + suppImage μ₁ (fun x => s * X x) lam 0) / 32 := by
  obtain ⟨i, d, m, n⟩ := mulEq_644 ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨⟨hneg, hpos⟩, -⟩ := mulBoundAux_147 μ₁ μ₂ h₁ h₂ X Y s hs 0
  simp only [Int.cast_zero, neg_zero] at hneg hpos
  have key := hZImpl (μ₁.productLaw μ₂) (fun ω => s * Y ω.2) (fun ω => s * X ω.1) (fun ω => mu ω.2) W
    (IndepMultiply.mulNonnegMatrix μ₁ μ₂ h₁ h₂) i d m n (hneg.trans ht) (hpos.trans ht)
  rw [IndepMultiply.lamEq_27 μ₁ μ₂ h₁ (fun y => s * Y y) mu,
    IndepMultiply.mulEqAndTrueGt μ₁ μ₂ h₂ (fun x => 0 < s * X x)] at key
  have w₁ : μ₁.massOf (fun x => 0 < s * X x) ≤ μ₁.massOf (fun x => (0 : ℝ) < ((s * X x : ℤ) : ℝ)) :=
    unfoldMatrixLe_2 μ₁ h₁ fun x h => by exact_mod_cast h
  have w₂ := IndepMultiply.lamBound_37 μ₁ h₁ (fun x => s * X x) lam 0
  linarith
/-- 化简左端为 1。 -/ private lemma oneEq_178 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (X : Ω → ℤ) (lam : Ω → α)
    (h₁ : suppImage μ (fun ω => 1 * X ω) lam 0 ≤ 0) (h₂ : suppImage μ (fun ω => -1 * X ω) lam 0 ≤ 0) :
    μ.massOf (fun ω => X ω = 0) = 1 := by
  apply oneEq_134 μ hμ
  have p₁ := IndepMultiply.lamBound_37 μ hμ (fun ω => 1 * X ω) lam 0
  have p₂ := IndepMultiply.lamBound_37 μ hμ (fun ω => -1 * X ω) lam 0
  have := addBound_91 μ hμ (E := fun ω => (0 : ℝ) < ((1 * X ω : ℤ) : ℝ))
    (F := fun ω => (0 : ℝ) < ((-1 * X ω : ℤ) : ℝ)) (G := fun ω => ¬ X ω = 0) fun ω h => by
      rcases lt_or_gt_of_ne h with h | h
      · right
        have : (X ω : ℝ) < 0 := by exact_mod_cast h
        push_cast
        linarith
      · left
        have : (0 : ℝ) < X ω := by exact_mod_cast h
        push_cast
        linarith
  linarith
/-- 选取 θ 使 0 < θ。 -/ theorem suppImageBound_3 : EntropyRules → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧
    ∀ {Ω₁ Ω₂ α β γ : Type} (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
      (W : Ω₁ × Ω₂ → γ),
    LamCond_10 ε μ₁ μ₂ X lam Y mu W →
    (arithmeticOrder_4 μ₁ μ₂ X Y 0 ≤ θ → (μ₁.productLaw μ₂).massOf (fun ω => X ω.1 = 0 ∧ Y ω.2 = 0) = 1) ∧
    ∀ r R : ℕ, 1 ≤ r → arithmeticOrder_4 μ₁ μ₂ X Y r ≤ θ → (r : ℝ) ≤ θ * R →
      suppImage_2 μ₁ X lam (4 * R) + suppImage_2 μ₂ Y mu (4 * R) ≤
        (suppImage_2 μ₁ X lam R + suppImage_2 μ₂ Y mu R) / 8 := by
  intro bGt ε hε hSubMemPow
  obtain ⟨θ₁, hθ₁, hBGt_5, hD⟩ := matrixCondPos bGt ε hε hSubMemPow
  obtain ⟨realA3, hθ₀, -, hZImpl⟩ := matrixCondPos_2 bGt ε hε hSubMemPow
  refine ⟨min θ₁ realA3, lt_min hθ₁ hθ₀, (min_le_left _ _).trans (by linarith), ?_⟩
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W H
  have h₁ := H.1
  have h₂ := H.2.1
  have hp : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hn : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1 := Or.inr rfl
  refine ⟨fun ht => ?_, fun r R hr ht hrR => ?_⟩
  · have ht' : arithmeticOrder_4 μ₁ μ₂ X Y 0 ≤ realA3 := ht.trans (min_le_right _ _)
    have a₁ := lamBound_38 hZImpl μ₁ μ₂ X lam Y mu W H 1 hp ht'
    have a₂ := lamBound_38 hZImpl μ₁ μ₂ X lam Y mu W H (-1) hn ht'
    have b₁ := mulLeLam_6 hZImpl μ₁ μ₂ X lam Y mu W H 1 hp ht'
    have b₂ := mulLeLam_6 hZImpl μ₁ μ₂ X lam Y mu W H (-1) hn ht'
    have c₁ := suppImageNonneg μ₁ h₁ (fun x => 1 * X x) lam 0
    have c₂ := suppImageNonneg μ₁ h₁ (fun x => -1 * X x) lam 0
    have d₁ := suppImageNonneg μ₂ h₂ (fun y => 1 * Y y) mu 0
    have d₂ := suppImageNonneg μ₂ h₂ (fun y => -1 * Y y) mu 0
    rw [IndepMultiply.mulEq_438 μ₁ μ₂ (fun x => X x = 0) (fun y => Y y = 0),
      oneEq_178 μ₁ h₁ X lam (by linarith) (by linarith),
      oneEq_178 μ₂ h₂ Y mu (by linarith) (by linarith), one_mul]
  · have hθ : min θ₁ realA3 ≤ θ₁ := min_le_left _ _
    have ht' : arithmeticOrder_4 μ₁ μ₂ X Y r ≤ θ₁ := ht.trans hθ
    have hMulEqMulLeMulOfNonnegRight_12 : (r : ℝ) ≤ θ₁ * R := hrR.trans (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg R))
    have hR : 1 ≤ R := by
      have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have h4 : θ₁ * R ≤ 1 / 4 * R := mul_le_mul_of_nonneg_right hBGt_5 (Nat.cast_nonneg R)
      have : (1 : ℝ) ≤ R := by linarith
      exact_mod_cast this
    have a₁ := lamBound_44 hD μ₁ μ₂ X lam Y mu W H 1 hp r R hR hMulEqMulLeMulOfNonnegRight_12 ht'
    have a₂ := lamBound_44 hD μ₁ μ₂ X lam Y mu W H (-1) hn r R hR hMulEqMulLeMulOfNonnegRight_12 ht'
    have b₁ := mulLeLam_8 hD μ₁ μ₂ X lam Y mu W H 1 hp r R hR hMulEqMulLeMulOfNonnegRight_12 ht'
    have b₂ := mulLeLam_8 hD μ₁ μ₂ X lam Y mu W H (-1) hn r R hR hMulEqMulLeMulOfNonnegRight_12 ht'
    have c₁ := suppImageNonneg μ₁ h₁ (fun x => 1 * X x) lam R
    have c₂ := suppImageNonneg μ₁ h₁ (fun x => -1 * X x) lam R
    have d₁ := suppImageNonneg μ₂ h₂ (fun y => 1 * Y y) mu R
    have d₂ := suppImageNonneg μ₂ h₂ (fun y => -1 * Y y) mu R
    rw [suppImageEqLam, suppImageEqLam, suppImageEqLam, suppImageEqLam]
    linarith
end Corollaries.SumProduct.CuspFormENNRealCond
end
end

end
