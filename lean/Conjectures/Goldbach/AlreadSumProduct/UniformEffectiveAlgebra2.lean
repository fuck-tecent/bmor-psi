import Conjectures.Goldbach.AlreadSumProduct.GrowthFunctionSizes5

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

/-! 统一估计方程解与生成元的高度。 -/

/- P.M18099 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra.IsHomogGenCond_2
open Arithmetic.V.SubIffFam
/-- 证明 AbcStatement.ht x 非负。 -/ theorem valNonneg2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
/-- 证明 (b + 2) ^ (2 * a + 4) ≤ G b。 -/ theorem powBoundAux_295 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : (b + 2) ^ (2 * a + 4) ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithmeticAux
  calc (b + 2) ^ (2 * a + 4) ≤ (a + b + 2) ^ (2 * a + 4) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)
/-- 证明 b + 2 ≤ G b。 -/ theorem addBound_9 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) _) (powBoundAux_295 hG b)
/-- 证明 x * y + x + y + 1 ≤ G u。 -/ theorem matEqPlace {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) {x y u : ℕ} (hx : x ≤ u) (hy : y ≤ u) :
    x * y + x + y + 1 ≤ G u := by
  refine le_trans ?_ (powBoundAux_295 hG u)
  calc x * y + x + y + 1 = (x + 1) * (y + 1) := by ring
    _ ≤ (u + 2) * (u + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (u + 2) ^ 2 := by ring
    _ ≤ (u + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
/-- 归纳得 G^[i] g ≤ G^[j] g。 -/ theorem monotoneGtPow {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans ((Nat.le_add_right _ 2).trans (addBound_9 hG _))
/-- 证明 a ≤ G b。 -/ theorem powBoundAux_50 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : a ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithmeticAux
  exact le_trans (by omega) (Nat.le_self_pow (by positivity) _)
/-- 估计 (u : ℝ) * (1 + A) 的上界。 -/ theorem addBound_138 {u v : ℕ} {A X : ℝ} (hX : 1 ≤ X) (hA : A ≤ v * X) :
    (u : ℝ) * (1 + A) ≤ ((u * v + u + v + 1 : ℕ) : ℝ) * X := by
  push_cast
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have hvAux : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  nlinarith [mul_le_mul_of_nonneg_left hA hu]
end Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra.IsHomogGenCond_2
namespace Arithmetic.V.SubIffFam
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.MvPolyPolyRootClsData Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
  Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra.IsHomogGenCond_2 Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory AbcStatement
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
/-- 证明条件 ArithCond_10。 -/ theorem hstepHquot (relation : MonotoneCondCond_3) (derivative : CharZeroMvPolyCond_10) (factor : NumFieldPolyCond_3) :
    ArithCond_10 := by
  intro a G G' hstepA hquot hetale hRangeFilter g s F K γ ι _ _ _ _ _ _ c e ρ x hι hγ hρ hx hind
  classical
  have hG := hstepA.1
  have hB : ∀ i, G^[i + 1] g = G (G^[i] g) := fun i => Function.iterate_succ_apply' G i g
  have hValueNonneg_35 : ∀ i {u v : ℕ}, u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[i + 1] g :=
    fun i _ _ hu hvAux => (hB i).symm ▸ matEqPlace hG hu hvAux
  have hmono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => monotoneGtPow hG g h
  set S := ∑ k, ht (c k) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => valNonneg2 (c k)
  obtain ⟨P, hPb, hP0, hPx⟩ := relation a G hG hetale g s F K γ ι c e ρ x hι hρ hx
  obtain ⟨V, μ, hVW, hV1, hμ, hVx, hCombEqSubMem, hxl⟩ := derivative s F K ι (subst c P) x (x ∘ e) hP0 hind hPx
  have hNatDegreeEq : (subst c P).totalDegree ≤ G^[2] g := by
    refine le_trans ?_ hPb.1
    exact polynomialLeNatDegree _ (fun j => by
      rcases j with k | j
      · exact (totalDegree_C _).le.trans zero_le_one
      · exact (totalDegree_X j).le) P
  have hNatDegreeEq_7 : V.totalDegree ≤ G^[2] g := (totalDegreeBound_5 hP0 hVW).trans hNatDegreeEq
  have hs : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  have hcard : card (ι ⊕ Option (Fin s)) ≤ 2 * a + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega
  have hLogEq_70 : ∀ α, ht ((subst c P).coeff α) ≤ G (G^[2] g) * (1 + S) := by
    intro α
    rw [mvPolyEq_64, mvPolyEqAeval_9]
    exact hquot _ F γ c _ ⟨_, 1, boundedDegreeSumAlgEquiv (boundedDegreeRename hPb Sum.swap) α, boundedDegreeMvPoly_2 _, by simp,
      by simp⟩
  have hHPdegEq := hRangeFilter (G^[2] g) F (ι ⊕ Option (Fin s)) (subst c P) V _ hcard hP0 hNatDegreeEq hLogEq_70 hVW hV1
  set germAux_16 : K := ∑ l, (μ l : K) * x l with hLeTransEq_21
  have hAevalEq_77 : ∀ R : MvPolynomial (ι ⊕ Option (Fin s)) F, aeval (fun o : Option (Fin s) => o.elim germAux_16 (x ∘ e)) (mvPolyAux_228 μ R) =
      aeval (elimAux_17 μ x (x ∘ e)) R := by
    intro R
    rw [mvPolyAux_228, ← AlgHom.comp_apply, comp_aeval]
    refine congrArg (fun f => aeval f R) (funext fun i => ?_)
    rcases i with l | (_ | i) <;> simp [elimAux_17, hLeTransEq_21]
  set V₁ := mvPolyAux_228 μ V with hV₁
  have hAevalEq_73 : aeval (fun o : Option (Fin s) => o.elim germAux_16 (x ∘ e)) V₁ = 0 := by rw [hV₁, hAevalEq_77]; exact hVx
  have hHmono : V₁ ≠ 0 := by
    intro h0
    apply hCombEqSubMem
    rw [← hAevalEq_77, ← pderivEqMvPoly_2, ← hV₁, h0, map_zero, map_zero]
  obtain ⟨V₂, hFactor_3, hFactor_2, hFactor_4, hd0Aux, hminAux⟩ := factor s F K V₁ germAux_16 (x ∘ e) hHmono hind hAevalEq_73
  have hTotalDegreeEq_4 : V₁.totalDegree ≤ G^[2] g := (mvPolyLeTotalDegree_3 μ V).trans hNatDegreeEq_7
  have hTotalDegreeEq_3 : V₂.totalDegree ≤ G^[2] g := (totalDegreeBound_5 hHmono hFactor_3).trans hTotalDegreeEq_4
  have h2 : 2 ≤ G^[2] g := by rw [hB 1]; exact (Nat.le_add_left 2 _).trans (addBound_9 hG _)
  have eqnsAux_3 : ∀ {τ : Type} (i : τ ⊕ (ι ⊕ Option (Fin s))), BddDegA (G^[2] g)
      ((Sum.elim (fun k => X (Sum.inl k)) (Sum.elim (fun l => C (μ l : ℤ)) (fun o => X (Sum.inr o)))) i :
        MvPolynomial (τ ⊕ Option (Fin s)) ℤ) := by
    intro τ i
    rcases i with k | l | o
    · exact boundedDegree (by omega) (boundedDegreeMvPoly _)
    · refine boundedDegreeMvPoly_4 ?_
      simpa using (hμ l).trans (hNatDegreeEq.trans Nat.lt_two_pow_self.le)
    · exact boundedDegree (by omega) (boundedDegreeMvPoly _)
  have hMvPolyBddDegree : ∀ {τ : Type} {m : ℕ} {R : MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ}, BddDegA m R →
      BddDegA (m + m * G^[2] g) (mvPolyAux_198 μ R) := fun hR => aevalLeSupportCoeff hR _ eqnsAux_3
  have hCoeffLeTotalDegree : ∀ β, ht (V₁.coeff β) ≤ G ((V.totalDegree + 1 + V.support.card) +
      (V.totalDegree + 1 + V.support.card) * G^[2] g) * (1 + ∑ α : V.support, ht (V.coeff α)) := by
    intro β
    have hSupportEq_7 : V₁ = mvPolyAux_211 (fun α : V.support => V.coeff α) (mvPolyAux_198 μ (specIdentity V id)) := by
      rw [mvPolyEq_60, mvPolyEqQ V id _ (fun _ => rfl)]
    rw [hSupportEq_7, mvPolyEqAeval_9]
    exact hquot _ F V.support _ _ ⟨_, 1, boundedDegreeSumAlgEquiv
      (boundedDegreeRename (hMvPolyBddDegree (specEqBound V id)) Sum.swap) β, boundedDegreeMvPoly_2 _, by simp, by simp⟩
  have hcardA : card (Option (Fin s)) ≤ 2 * a + 1 := by simp; omega
  obtain ⟨d, hd⟩ : ∃ d, V₂.degreeOf none = d := ⟨_, rfl⟩
  rw [hd] at hd0Aux hminAux
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero hd0Aux.ne'
  have hQ₂ : (optionEquivLeft F (Fin s) V₂).natDegree = d + 1 := (natDegree_optionEquivLeft F V₂).trans hd
  set c' : γ ⊕ (V.support ⊕ V₂.support) → F := Sum.elim c (Sum.elim (fun α => V.coeff α) (fun β => V₂.coeff β))
    with hc'
  obtain ⟨hMvPolySupport_2, hVh, hMvPolySupport⟩ : ∃ hMvPolySupport_2 : MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ (ι ⊕ Option (Fin s))) ℤ,
      mvPolyAux_211 c' hMvPolySupport_2 = V ∧ BddDegA (V.totalDegree + 1 + V.support.card) hMvPolySupport_2 :=
    ⟨specIdentity V fun α => Sum.inr (Sum.inl α), mvPolyEqQ _ _ _ fun _ => rfl, specEqBound _ _⟩
  obtain ⟨W₂, hPolyMvPoly_10, hPolyMvPoly_11⟩ : ∃ W₂ : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      W₂.map (mvPolyAux_211 c').toRingHom = optionEquivLeft F (Fin s) V₂ ∧
        NatDegreeBddDegreeCond (V₂.totalDegree + 1 + V₂.support.card) W₂ :=
    ⟨aevalEq_20 (specIdentity V₂ fun β => Sum.inr (Sum.inr β)), by rw [aevalEqEqOptionEquivLeft, mvPolyEqQ V₂ (fun β => Sum.inr (Sum.inr β)) c' fun _ => rfl],
      aevalEq_99 (specEqBound _ _)⟩
  have hℓ : mvPolyAux_211 c' (W₂.coeff (d + 1)) = (optionEquivLeft F (Fin s) V₂).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hQ₂, ← hPolyMvPoly_10, Polynomial.coeff_map]; rfl
  have hValueNonneg_25 : mvPolyAux_211 c' (W₂.coeff (d + 1)) ≠ 0 := by
    rw [hℓ, Ne, Polynomial.leadingCoeff_eq_zero, EmbeddingLike.map_eq_zero_iff]
    rintro rfl
    simp at hd
  obtain ⟨mvPolyAux_1023, hBmap, hBBound_6⟩ : ∃ mvPolyAux_1023 : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      mvPolyAux_1023.map (mvPolyAux_211 c').toRingHom = optionEquivLeft F (Fin s) (mvPolyAux_228 μ (pderiv (Sum.inr none) V)) ∧
        NatDegreeBddDegreeCond (2 * (V.totalDegree + 1 + V.support.card) +
          2 * (V.totalDegree + 1 + V.support.card) * G^[2] g) mvPolyAux_1023 :=
    ⟨aevalEq_20 (mvPolyAux_198 μ (pderiv (Sum.inr (Sum.inr none)) hMvPolySupport_2)),
      by rw [aevalEqEqOptionEquivLeft, mvPolyEq_60, ← pderivEqMvPoly, hVh],
      aevalEq_99 (hMvPolyBddDegree (boundedDegreeMvPoly_5 hMvPolySupport _))⟩
  have hA : ∀ l, ∃ localizationAwayAux_14 : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      localizationAwayAux_14.map (mvPolyAux_211 c').toRingHom = optionEquivLeft F (Fin s) (mvPolyAux_228 μ (-pderiv (Sum.inl l) V)) ∧
        NatDegreeBddDegreeCond (2 * (V.totalDegree + 1 + V.support.card) +
          2 * (V.totalDegree + 1 + V.support.card) * G^[2] g) localizationAwayAux_14 := fun l =>
    ⟨aevalEq_20 (mvPolyAux_198 μ (-pderiv (Sum.inr (Sum.inl l)) hMvPolySupport_2)),
      by rw [aevalEqEqOptionEquivLeft, mvPolyEq_60, map_neg, ← pderivEqMvPoly, hVh],
      aevalEq_99 (hMvPolyBddDegree (boundedDegree_5 (boundedDegreeMvPoly_5 hMvPolySupport _)))⟩
  choose localizationAwayAux_14 hMapRingHom hAb using hA
  have he := algebraMapEqAeval_4 c' (x ∘ e)
  have oneLeExpExp : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K),
      evalDerivation (algebraMap F K ∘ c') (x ∘ e) y q =
        (q.map (mvPolyAux_211 c').toRingHom).eval₂ (aeval (x ∘ e)).toRingHom y := by
    intro q y
    rw [evalDerivation, Polynomial.eval₂_map, ← he]
  have hsum : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K) (D : ℕ),
      (q.map (mvPolyAux_211 c').toRingHom).natDegree ≤ D →
        ∑ k ∈ Finset.range (D + 1), derivationAux_2 (algebraMap F K ∘ c') (x ∘ e) (q.coeff k) * y ^ k =
          evalDerivation (algebraMap F K ∘ c') (x ∘ e) y q := by
    intro q y D hD
    rw [oneLeExpExp, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hD)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he, Polynomial.coeff_map]
    rfl
  have hIdealInclusionEqDifPos : derivationAux_2 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ≠ 0 := by
    rw [he]
    exact fun h => hValueNonneg_25 (hind (h.trans (map_zero _).symm))
  have evalEqNatDegree : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (D : ℕ),
      (q.map (mvPolyAux_211 c').toRingHom).natDegree ≤ D →
        evalDerivation (algebraMap F K ∘ c') (x ∘ e) (derivationAux_2 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * germAux_16)
          (evalIff (W₂.coeff (d + 1)) D q) =
        derivationAux_2 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ^ D * evalDerivation (algebraMap F K ∘ c') (x ∘ e) germAux_16 q := by
    intro q D hD
    rw [evalDerivation, evalIffEqRange, hsum q germAux_16 D hD]
  have hOneBound_30 : evalDerivation (algebraMap F K ∘ c') (x ∘ e) germAux_16 mvPolyAux_1023 = aeval (elimAux_17 μ x (x ∘ e)) (pderiv (Sum.inr none) V) := by
    rw [oneLeExpExp, hBmap, optionEquivLeftEqAeval_4, hAevalEq_77]
  have hAv : ∀ l, evalDerivation (algebraMap F K ∘ c') (x ∘ e) germAux_16 (localizationAwayAux_14 l) =
      -aeval (elimAux_17 μ x (x ∘ e)) (pderiv (Sum.inl l) V) := by
    intro l
    rw [oneLeExpExp, hMapRingHom, optionEquivLeftEqAeval_4, hAevalEq_77, map_neg]
  have hAlgebraMapEq_96 : evalDerivation (algebraMap F K ∘ c') (x ∘ e) germAux_16 W₂ = 0 := by
    rw [oneLeExpExp, hPolyMvPoly_10, optionEquivLeftEqAeval_4]
    exact hFactor_4
  have finiteIndexAux_27 : (evalIff (W₂.coeff (d + 1)) d W₂).degree < ↑(d + 1) :=
    Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le (evalIffLeD _ d W₂))
  have hDegreeEqMinpoly : (Polynomial.X ^ (d + 1) + evalIff (W₂.coeff (d + 1)) d W₂).degree = ↑(d + 1) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]), Polynomial.degree_X_pow]
  have hAlgebraMapCoeff : evalDerivation (algebraMap F K ∘ c') (x ∘ e) (derivationAux_2 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * germAux_16)
      (Polynomial.X ^ (d + 1) + evalIff (W₂.coeff (d + 1)) d W₂) = 0 := by
    have h1 := hsum W₂ germAux_16 (d + 1) (by rw [hPolyMvPoly_10, hQ₂])
    rw [hAlgebraMapEq_96, Finset.sum_range_succ] at h1
    rw [evalDerivation, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, evalIffEqRange]
    linear_combination (derivationAux_2 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1))) ^ d * h1
  have hθ : derivationAux_2 (algebraMap F K ∘ c') x (rename (Sum.map id e) (W₂.coeff (d + 1)) *
      ∑ l, C (μ l : ℤ) * X (Sum.inr l)) = derivationAux_2 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * germAux_16 := by
    rw [map_mul, map_sum, hLeTransEq_21]
    congr 1
    · simp [derivationAux_2, eval₂_rename, Sum.elim_comp_map]
    · simp [derivationAux_2]
  have hBD : (mvPolyAux_1023.map (mvPolyAux_211 c').toRingHom).natDegree ≤ 2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    Polynomial.natDegree_map_le.trans (hBBound_6.1.trans (Nat.le_add_right _ _))
  have hAD : ∀ l, ((localizationAwayAux_14 l).map (mvPolyAux_211 c').toRingHom).natDegree ≤ 2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    fun l => Polynomial.natDegree_map_le.trans ((hAb l).1.trans (Nat.le_add_right _ _))
  have hg : ∀ {i j u v : ℕ}, i + 1 = j → u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[j] g :=
    fun hij hu hvAux => hij ▸ (hB _).symm ▸ matEqPlace hG hu hvAux
  have hfin : ∀ {i u : ℕ}, u ≤ G^[i] g → i ≤ 9 → u ≤ G' g := fun hu hi => (hu.trans (hmono hi)).trans (hstepA.2 g)
  have hValEqOne_4 : V.support.card ≤ G^[3] g := by
    refine (supportLeTotalDegree_2 V).trans ?_
    rw [hB 2]
    refine le_trans ?_ (powBoundAux_295 hG _)
    calc (V.totalDegree + 1) ^ card (ι ⊕ Option (Fin s)) ≤ (G^[2] g + 2) ^ card (ι ⊕ Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have hSupportEqBy_12 : V₂.support.card ≤ G^[3] g := by
    refine (supportLeTotalDegree_2 V₂).trans ?_
    rw [hB 2]
    refine le_trans ?_ (powBoundAux_295 hG _)
    calc (V₂.totalDegree + 1) ^ card (Option (Fin s)) ≤ (G^[2] g + 2) ^ card (Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have h23 : G^[2] g ≤ G^[3] g := hmono (by norm_num)
  have zModCastHom_3 : G^[2] g ≤ G^[4] g := hmono (by norm_num)
  have hn₁ : V.totalDegree + 1 + V.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (hNatDegreeEq_7.trans h23) hValEqOne_4
    omega
  have hn₂ : V₂.totalDegree + 1 + V₂.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (hTotalDegreeEq_3.trans h23) hSupportEqBy_12
    omega
  set n₁ := V.totalDegree + 1 + V.support.card with totalDegreeSupport
  set n₂ := V₂.totalDegree + 1 + V₂.support.card with totalDegreeSupport_2
  have hm₁ : 2 * n₁ + 2 * n₁ * G^[2] g ≤ G^[6] g := by
    have h5 := hg (by norm_num : 4 + 1 = 5) hn₁ hn₁
    have h6Aux := hg (by norm_num : 5 + 1 = 6) (u := 2 * n₁) (v := G^[2] g) (by omega) (hmono (by norm_num))
    omega
  have hD : 2 * n₁ + 2 * n₁ * G^[2] g + n₂ ≤ G^[7] g := by
    have := hg (by norm_num : 6 + 1 = 7) hm₁ (hn₂.trans (hmono (by norm_num)))
    omega
  set D := 2 * n₁ + 2 * n₁ * G^[2] g + n₂ with den12
  have hAddEq_90 : D + D + D * D ≤ G' g := hfin (i := 8) (by have := hg (by norm_num : 7 + 1 = 8) hD hD; omega)
    (by norm_num)
  have hBddDegreeEq_5 : BddDegA D (W₂.coeff (d + 1)) := boundedDegree (by omega) (hPolyMvPoly_11.2 (d + 1))
  refine ⟨γ ⊕ (V.support ⊕ V₂.support), inferInstance, c', Sum.inl,
    rename (Sum.map id e) (W₂.coeff (d + 1)) * ∑ l, C (μ l : ℤ) * X (Sum.inr l),
    Polynomial.X ^ (d + 1) + evalIff (W₂.coeff (d + 1)) d W₂,
    evalIff (W₂.coeff (d + 1)) (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card)) mvPolyAux_1023,
    fun l => evalIff (W₂.coeff (d + 1)) (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card)) (localizationAwayAux_14 l),
    ⟨rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_, Polynomial.monic_X_pow_add finiteIndexAux_27, ?_⟩
  rotate_left 6
  · dsimp only
    rw [hθ]
    refine ⟨hAlgebraMapCoeff, algebraMapDerivation c' (x ∘ e) germAux_16 _ (d + 1) _ hDegreeEqMinpoly hValueNonneg_25 hminAux, ?_, fun l => ?_⟩
    · rw [evalEqNatDegree mvPolyAux_1023 _ hBD, hOneBound_30]
      exact mul_ne_zero (pow_ne_zero _ hIdealInclusionEqDifPos) hCombEqSubMem
    · rw [evalEqNatDegree mvPolyAux_1023 _ hBD, evalEqNatDegree (localizationAwayAux_14 l) _ (hAD l), hOneBound_30, hAv l, ← hxl l]
      ring
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h4 := hg (by norm_num : 3 + 1 = 4) hValEqOne_4 hSupportEqBy_12
    have hPowBound_78 : g ≤ G^[4] g := hmono (i := 0) (by norm_num)
    have h5 := hg (by norm_num : 4 + 1 = 5) (hγ.trans hPowBound_78) (v := V.support.card + V₂.support.card) (le_trans (by omega) h4)
    exact hfin (i := 5) (le_trans (by omega) h5) (by norm_num)
  · have hX : (1 : ℝ) ≤ 1 + S := by linarith
    have hcast : ∀ {i j : ℕ}, i ≤ j → ((G^[i] g : ℕ) : ℝ) * (1 + S) ≤ ((G^[j] g : ℕ) : ℝ) * (1 + S) :=
      fun h => mul_le_mul_of_nonneg_right (by exact_mod_cast hmono h) (by linarith)
    have hV4 : ∀ α, ht (V.coeff α) ≤ (G^[4] g : ℝ) * (1 + S) := fun α =>
      (hHPdegEq α).trans ((addBound_138 (u := G (G^[2] g)) (v := G (G^[2] g)) hX le_rfl).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hg (by norm_num : 3 + 1 = 4) (hB 2).ge (hB 2).ge)
          (by linarith)))
    have hSupportEqBy_5 : ∑ α : V.support, ht (V.coeff α) ≤ ((V.support.card * G^[4] g : ℕ) : ℝ) * (1 + S) := by
      refine (Finset.sum_le_card_nsmul (Finset.univ : Finset V.support) (fun α => ht (V.coeff α)) _
        fun α _ => hV4 α).trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      push_cast
      ring
    have hCoeffEqBy_8 : ∀ β, ht (V₁.coeff β) ≤ (G^[7] g : ℝ) * (1 + S) := by
      intro β
      refine (hCoeffLeTotalDegree β).trans ((addBound_138 hX hSupportEqBy_5).trans (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      have hu : G (n₁ + n₁ * G^[2] g) ≤ G^[6] g := by
        rw [hB 5]
        refine hG.1 ?_
        have := hg (by norm_num : 4 + 1 = 5) hn₁ zModCastHom_3
        omega
      have hvAux : V.support.card * G^[4] g ≤ G^[6] g := by
        have := hg (by norm_num : 4 + 1 = 5) (hValEqOne_4.trans (hmono (by norm_num))) (le_refl (G^[4] g))
        exact le_trans (by omega) (this.trans (hmono (by norm_num)))
      exact_mod_cast hg (by norm_num : 6 + 1 = 7) hu hvAux
    have hCoeffEqBy_6 : ∀ β, ht (V₂.coeff β) ≤ (G^[8] g : ℝ) * (1 + S) := by
      intro β
      refine (hRangeFilter (G^[2] g) F (Option (Fin s)) V₁ V₂ _ hcardA hHmono hTotalDegreeEq_4 hCoeffEqBy_8 hFactor_3 hFactor_2 β).trans
        ((addBound_138 (u := G (G^[2] g)) (v := G^[7] g) hX le_rfl).trans
          (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      exact_mod_cast hg (by norm_num : 7 + 1 = 8) ((hB 2).ge.trans (hmono (by norm_num))) le_rfl
    have hPowEq_25 : ((G^[8] g : ℕ) : ℝ) * (1 + S) ≤ G' g * (1 + S) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (hmono (by norm_num : 8 ≤ 9)).trans (hstepA.2 g)) (by linarith)
    intro k
    rcases k with k | α | β
    · have h1 : ht (c k) ≤ S := Finset.single_le_sum (fun k _ => valNonneg2 (c k)) (Finset.mem_univ k)
      have h2 : 1 ≤ G^[8] g := by
        rw [hB 7]
        exact le_trans (by omega) (addBound_9 hG (G^[7] g))
      have h2' : (1 : ℝ) ≤ G^[8] g := by exact_mod_cast h2
      refine le_trans ?_ hPowEq_25
      show ht (c k) ≤ _
      have := mul_le_mul_of_nonneg_right h2' (by linarith : (0 : ℝ) ≤ 1 + S)
      linarith
    · exact (hV4 α).trans ((hcast (by norm_num : 4 ≤ 8)).trans hPowEq_25)
    · exact (hCoeffEqBy_6 β).trans hPowEq_25
  · have htermA : ∀ l ∈ (Finset.univ : Finset ι), BddDegA (G^[2] g + 1)
        (C (μ l : ℤ) * X (Sum.inr l) : MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ ι) ℤ) := fun l _ =>
      boundedDegree_3 (boundedDegreeMvPoly_4 (by simpa using (hμ l).trans (hNatDegreeEq.trans Nat.lt_two_pow_self.le))) (boundedDegreeMvPoly _)
    refine boundedDegree ?_ (boundedDegree_3 (boundedDegreeRename (hPolyMvPoly_11.2 (d + 1)) (Sum.map id e))
      (boundedDegreeMembership_2 Finset.univ _ htermA))
    rw [Finset.card_univ]
    have ha4 : card ι ≤ G^[4] g := hι.trans ((powBoundAux_50 hG g).trans (hmono (i := 1) (by norm_num)))
    have h5 := hg (by norm_num : 4 + 1 = 5) zModCastHom_3 ha4
    have h6Aux := hg (by norm_num : 5 + 1 = 6) (v := G^[2] g + 1 + card ι) (hn₂.trans (hmono (by norm_num))) (le_trans (by omega) h5)
    exact hfin (i := 6) (le_trans (by omega) h6Aux) (by norm_num)
  · have hdd : d + 1 ≤ G^[2] g := hd ▸ (degreeOf_le_totalDegree V₂ none).trans hTotalDegreeEq_3
    refine boundedDegree_7 (polynomialAux_20 (evalIff_15 (D := d) hPolyMvPoly_11 (hPolyMvPoly_11.2 (d + 1)))
      (by omega)) ?_
    have h5 := hg (by norm_num : 4 + 1 = 5) (u := d) (by omega) hn₂
    exact hfin (i := 5) (by omega) (by norm_num)
  · exact boundedDegree_7 (evalIff_15 (boundedDegree_7 hBBound_6 (by omega)) hBddDegreeEq_5) hAddEq_90
  · exact fun l => boundedDegree_7 (evalIff_15 (boundedDegree_7 (hAb l) (by omega)) hBddDegreeEq_5) hAddEq_90
end Arithmetic.V.SubIffFam
end
end

/- P.M48827 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
open MvPolynomial
namespace CharZeroMvPolyCond_10
variable {s : ℕ} {F K ι : Type} [Field F] [Field K] [Algebra F K] [Fintype ι]
/-- 由 elim 构造 reindexA。 -/ def reindexA : ι ⊕ Option (Fin s) ≃ Option (ι ⊕ Fin s) where
  toFun := Sum.elim (fun l => some (.inl l)) fun o => o.elim none fun i => some (.inr i)
  invFun := fun o => o.elim (.inr none) (Sum.elim .inl fun i => .inr (some i))
  left_inv := by rintro (l | _ | i) <;> rfl
  right_inv := by rintro (_ | l | i) <;> rfl
/-- 用多元多项式定义 aevalEq_20。 -/ def aevalEq_20 : MvPolynomial (ι ⊕ Option (Fin s)) F ≃ₐ[F] Polynomial (MvPolynomial (ι ⊕ Fin s) F) :=
  (renameEquiv F reindexA).trans (optionEquivLeft F _)
/-- 用代入值定义 mvPolySubfield_3。 -/ def mvPolySubfield_3 (t : Fin s → K) : MvPolynomial (ι ⊕ Fin s) F →ₐ[F] MvPolynomial ι K :=
  aeval (Sum.elim X fun i => C (t i))
/-- 取值为 ∑ l, C (x l) * X l。 -/ def mvPolyAux_103 (x : ι → K) : MvPolynomial ι K := ∑ l, C (x l) * X l
/-- 给出 optionEquivLeft F S (pderiv none p) 的等价表达式。 -/ theorem optionEquivLeftEqPoly_3 {S : Type} (p : MvPolynomial (Option S) F) :
    optionEquivLeft F S (pderiv none p) = Polynomial.derivative (optionEquivLeft F S p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h =>
    cases n <;> simp [Derivation.leibniz, pderiv_X, Polynomial.derivative_mul, h, mul_comm]
omit [Fintype ι] in
/-- 给出 aevalEq_20 (pderiv (.inr none) p) 的等价表达式。 -/ theorem aevalEqEqPoly (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    aevalEq_20 (pderiv (.inr none) p) = Polynomial.derivative (aevalEq_20 p) := by
  have h := pderiv_rename (R := F) (reindexA (ι := ι) (s := s)).injective (.inr none) p
  simp only [aevalEq_20, AlgEquiv.trans_apply, renameEquiv_apply, ← h]
  exact optionEquivLeftEqPoly_3 _
/-- 给出 aeval (baseChangeToAffine x t) p 的等价表达式。 -/ theorem aevalEqAlgebraMap_9 (x : ι → K) (t : Fin s → K) (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    aeval (baseChangeToAffine x t) p = (aevalEq_20 p).eval₂ (mvPolySubfield_3 t).toRingHom (mvPolyAux_103 x) := by
  have hX : ∀ n, aeval (baseChangeToAffine x t) (X n : MvPolynomial (ι ⊕ Option (Fin s)) F) =
      (aevalEq_20 (X n : MvPolynomial (ι ⊕ Option (Fin s)) F)).eval₂ (mvPolySubfield_3 t).toRingHom (mvPolyAux_103 x) := by
    rintro (l | _ | i) <;> simp [aevalEq_20, reindexA, mvPolySubfield_3, baseChangeToAffine, mvPolyAux_103]
  induction p using MvPolynomial.induction_on with
  | C a => simp [aevalEq_20, mvPolySubfield_3, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h => rw [map_mul, map_mul, Polynomial.eval₂_mul, h, hX]
omit [Fintype ι] in
/-- 证明单射性。 -/ theorem injectiveAux_84 {t : Fin s → K} (ht : AlgebraicIndependent F t) :
    Function.Injective (mvPolySubfield_3 (F := F) (ι := ι) t) := by
  have h : (mvPolySubfield_3 (F := F) (ι := ι) t : MvPolynomial (ι ⊕ Fin s) F →ₐ[F] MvPolynomial ι K) =
      (mapAlgHom (aeval t)).comp (sumAlgEquiv F ι (Fin s)).toAlgHom := by
    apply MvPolynomial.algHom_ext
    rintro (l | i) <;> simp [mvPolySubfield_3, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  rw [h]
  exact (map_injective _ (algebraicIndependent_iff_injective_aeval.mp ht)).comp
    (sumAlgEquiv F ι (Fin s)).injective
/-- 选取 V 使 Irreducible V。 -/ theorem irreducibleEqZero {A B : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [CommRing B]
    [IsDomain B] (φ : A →+* B) {W : A} (hW : W ≠ 0) (hz : φ W = 0) :
    ∃ V, Irreducible V ∧ V ∣ W ∧ φ V = 0 := by
  revert hW hz
  refine UniqueFactorizationMonoid.induction_on_prime W ?_ ?_ ?_
  · intro h
    exact absurd rfl h
  · intro u hu _ hz
    exact absurd hz (hu.map φ).ne_zero
  · intro a p _ hp ih hW hz
    rw [map_mul] at hz
    rcases mul_eq_zero.mp hz with h | h
    · exact ⟨p, hp.irreducible, dvd_mul_right p a, h⟩
    · obtain ⟨V, hV, hd, hz'⟩ := ih (right_ne_zero_of_mul hW) h
      exact ⟨V, hV, hd.mul_left p, hz'⟩
/-- 证明 (aeval g p).totalDegree ≤ p.totalDegree。 -/ theorem polynomialLeNatDegree {σ τ R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (g : σ → MvPolynomial τ A) (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (aeval g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (g i ^ m i).totalDegree ≤ ∑ i ∈ m.support, m i :=
        Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hg i))
    _ ≤ p.totalDegree := le_totalDegree hm
/-- 证明 (pderiv i p).totalDegree ≤ p.totalDegree。 -/ theorem pderivEqZero {σ R : Type} [CommSemiring R] (i : σ) (p : MvPolynomial σ R) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  refine Finset.sup_le fun m hm => ?_
  rw [mem_support_iff, coeff_pderiv] at hm
  have hmem : m + Finsupp.single i 1 ∈ p.support := mem_support_iff.mpr (left_ne_zero_of_mul hm)
  refine le_trans ?_ (le_totalDegree hmem)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  exact Nat.le_add_right _ _
/-- 选取满足所列约束的 μ。 -/ theorem evalNeZero [CharZero K] {Q : MvPolynomial ι K} (hQ : Q ≠ 0) {d : ℕ} (hd : Q.totalDegree ≤ d) :
    ∃ μ : ι → ℕ, (∀ l, μ l ≤ d) ∧ eval (fun l => (μ l : K)) Q ≠ 0 := by
  classical
  by_contra hNeA
  push Not at hNeA
  apply hQ
  refine eq_zero_of_eval_zero_at_prod_finset Q (fun _ => (Finset.range (d + 1)).image (Nat.cast : ℕ → K))
    (fun l => ?_) (fun y hy => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree Q l).trans hd)
  · choose μ hμ using fun l => Finset.mem_image.mp (hy l)
    have hy' : y = fun l => (μ l : K) := funext fun l => ((hμ l).2).symm
    rw [hy']
    exact hNeA μ (fun l => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hμ l).1))
/-- 化简左端为 aeval (elimAux_17 μ x t) p。 -/ theorem evalEqAeval_11 (μ : ι → ℕ) (x : ι → K) (t : Fin s → K)
    (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    eval (fun l => (μ l : K)) (aeval (baseChangeToAffine x t) p) = aeval (elimAux_17 μ x t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n h =>
    simp only [map_mul, h]
    rcases n with l | _ | i <;> simp [baseChangeToAffine, elimAux_17, mul_comm]
/-- 将左端的偏导数写成右端的代入值。 -/ theorem pderivEqAeval_5 (x : ι → K) (t : Fin s → K) (l : ι)
    (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    pderiv l (aeval (baseChangeToAffine x t) p) = aeval (baseChangeToAffine x t) (pderiv (.inl l) p) +
      C (x l) * aeval (baseChangeToAffine x t) (pderiv (.inr none) p) := by
  classical
  have hX : ∀ n, pderiv l (baseChangeToAffine x t n) =
      aeval (baseChangeToAffine x t) (pderiv (.inl l) (X n : MvPolynomial (ι ⊕ Option (Fin s)) F)) +
        C (x l) * aeval (baseChangeToAffine x t) (pderiv (.inr none) (X n : MvPolynomial (ι ⊕ Option (Fin s)) F)) := by
    rintro (j | _ | i)
    · by_cases hj : j = l
      · subst hj
        simp [baseChangeToAffine]
      · simp [baseChangeToAffine, pderiv_X_of_ne hj, pderiv_X_of_ne (Sum.inl_injective.ne hj)]
    · simp [baseChangeToAffine, pderiv_X, Pi.single_apply]
    · simp [baseChangeToAffine]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p n h =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, aeval_X, h, hX]
    ring
/-- 证明左端非零。 -/ theorem eval₂_derivative_ne_zero {R B : Type} (k L : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CharZero R] [CommRing B] [IsDomain B] [Field k] [Algebra R k] [IsFractionRing R k] [Field L] [Algebra B L]
    [IsFractionRing B L] (ψ : R →+* B) (hψ : Function.Injective ψ) {p : Polynomial R} (hp : Irreducible p)
    (hdegAux : p.natDegree ≠ 0) {θ : B} (hθ : p.eval₂ ψ θ = 0) : (Polynomial.derivative p).eval₂ ψ θ ≠ 0 := by
  have hg : Function.Injective ((algebraMap B L).comp ψ) := (IsFractionRing.injective B L).comp hψ
  have hj : (IsFractionRing.lift (K := k) hg).comp (algebraMap R k) = (algebraMap B L).comp ψ := by
    ext r
    exact IsFractionRing.lift_algebraMap hg r
  have heval : ∀ q : Polynomial R, (q.map (algebraMap R k)).eval₂ (IsFractionRing.lift hg) (algebraMap B L θ) =
      algebraMap B L (q.eval₂ ψ θ) := by
    intro q
    rw [Polynomial.eval₂_map, hj, Polynomial.hom_eval₂]
  have hIsPrimitiveEq := ((hp.isPrimitive hdegAux).irreducible_iff_irreducible_map_fraction_map (K := k)).mp hp
  have hsep : (p.map (algebraMap R k)).Separable := by
    rw [Polynomial.separable_iff_derivative_ne_zero hIsPrimitiveEq, Polynomial.derivative_map]
    exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective R k)).mpr
      fun h => hdegAux (Polynomial.derivative_eq_zero.mp h)
  have h1 := hsep.eval₂_derivative_ne_zero (IsFractionRing.lift hg) (x := algebraMap B L θ)
    (by rw [heval, hθ, map_zero])
  rw [Polynomial.derivative_map, heval] at h1
  exact fun h => h1 (by rw [h, map_zero])
/-- 估计 (baseChangeToAffine x t n).totalDegree 的上界。 -/ theorem totalDegreeLeOne (x : ι → K) (t : Fin s → K) (n : ι ⊕ Option (Fin s)) :
    (baseChangeToAffine x t n).totalDegree ≤ 1 := by
  rcases n with l | _ | i
  · exact (totalDegree_X l).le
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_X l).le
  · simp [baseChangeToAffine]
/-- 证明左端非零。 -/ theorem aevalNeZero_17 [CharZero F] {x : ι → K} {t : Fin s → K} (ht : AlgebraicIndependent F t)
    {V : MvPolynomial (ι ⊕ Option (Fin s)) F} (hV : Irreducible V) (hz : aeval (baseChangeToAffine x t) V = 0) :
    aeval (baseChangeToAffine x t) (pderiv (.inr none) V) ≠ 0 := by
  have hirr : Irreducible (aevalEq_20 V) :=
    (MulEquiv.irreducible_iff (aevalEq_20 (F := F) (ι := ι) (s := s)).toMulEquiv).mpr hV
  have hpz : (aevalEq_20 V).eval₂ (mvPolySubfield_3 t).toRingHom (mvPolyAux_103 x) = 0 := by
    rw [← aevalEqAlgebraMap_9]
    exact hz
  have hdegAux : (aevalEq_20 V).natDegree ≠ 0 := by
    intro h0
    have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hc, Polynomial.eval₂_C] at hpz
    have h1 : (aevalEq_20 V).coeff 0 = 0 := injectiveAux_84 ht (by simpa using hpz)
    exact hirr.ne_zero (by rw [hc, h1, map_zero])
  rw [aevalEqAlgebraMap_9, aevalEqEqPoly]
  exact eval₂_derivative_ne_zero (FractionRing (MvPolynomial (ι ⊕ Fin s) F)) (FractionRing (MvPolynomial ι K)) _
    (injectiveAux_84 ht) hirr hdegAux hpz
end CharZeroMvPolyCond_10
open CharZeroMvPolyCond_10 in
/-- 证明条件 CharZeroMvPolyCond_10。 -/ theorem charZeroCharZeroOfInjectiveAlgebra_4 : CharZeroMvPolyCond_10 := by
  intro s F K ι _ _ _ _ _ W x t hW ht hz
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨V, hirr, hdvd, hV⟩ := irreducibleEqZero (aeval (baseChangeToAffine x t)).toRingHom hW hz
  replace hV : aeval (baseChangeToAffine x t) V = 0 := hV
  have hD := aevalNeZero_17 ht hirr hV
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.mp hirr.ne_zero
  obtain ⟨c, hc⟩ : ∃ c, c = (V.coeff α)⁻¹ := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hc ▸ inv_ne_zero hα
  have hcKImpl : algebraMap F K c ≠ 0 := (map_ne_zero _).mpr hc0
  have hAevalEqAlgebraMap_3 : ∀ P, aeval (baseChangeToAffine x t) (C c * P) = C (algebraMap F K c) * aeval (baseChangeToAffine x t) P := by
    intro P
    rw [map_mul, aeval_C, MvPolynomial.algebraMap_apply]
  have hVW : C c * V ∣ W := (IsUnit.mul_left_dvd ((Ne.isUnit hc0).map C)).mpr hdvd
  have hQ : aeval (baseChangeToAffine x t) (pderiv (.inr none) (C c * V)) ≠ 0 := by
    rw [pderiv_C_mul, hAevalEqAlgebraMap_3]
    exact mul_ne_zero (by simpa using hcKImpl) hD
  have hdegAux : (aeval (baseChangeToAffine x t) (pderiv (.inr none) (C c * V))).totalDegree ≤ W.totalDegree := by
    obtain ⟨U, hU⟩ := hVW
    have hU0Aux : U ≠ 0 := by
      rintro rfl
      exact hW (by simpa using hU)
    have hV0 : C c * V ≠ 0 := mul_ne_zero (by simpa using hc0) hirr.ne_zero
    have h1 := polynomialLeNatDegree (R := F) (A := K) (baseChangeToAffine x t) (totalDegreeLeOne x t)
      (pderiv (.inr none) (C c * V))
    have h2 := pderivEqZero (.inr none) (C c * V)
    have h3 : (C c * V).totalDegree ≤ W.totalDegree := by
      rw [hU, totalDegree_mul_of_isDomain hV0 hU0Aux]
      exact Nat.le_add_right _ _
    exact h1.trans (h2.trans h3)
  obtain ⟨μ, hμ, hMulEqSubEqZero_2⟩ := evalNeZero hQ hdegAux
  refine ⟨C c * V, μ, hVW, ⟨α, by rw [coeff_C_mul, hc, inv_mul_cancel₀ hα]⟩, hμ, ?_, ?_, ?_⟩
  · rw [← evalEqAeval_11, hAevalEqAlgebraMap_3, hV, mul_zero, map_zero]
  · rwa [← evalEqAeval_11]
  · intro l
    have h := pderivEqAeval_5 x t l (C c * V)
    rw [hAevalEqAlgebraMap_3, hV, mul_zero, map_zero] at h
    have h2 := congrArg (eval fun l => (μ l : K)) h
    rw [map_zero, map_add, MvPolynomial.eval_mul, eval_C, evalEqAeval_11, evalEqAeval_11] at h2
    linear_combination -h2
end Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
end
end

/- P.M60546 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Height
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
namespace MapConstConstApplyTheory
variable {F γ : Type} [Field F] [Fintype γ] {s : ℕ}
/-- 给出 subst c (monomial m a) 的等价表达式。 -/ private lemma monomialEqInl (c : γ → F) (m : γ ⊕ Fin s →₀ ℕ) (a : ℤ) :
    subst c (monomial m a) = C ((a : F) * ∏ k, c k ^ m (Sum.inl k)) * ∏ i, X i ^ m (Sum.inr i) := by
  simp only [subst]
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp [map_mul, map_prod, map_pow, mul_assoc]
/-- 给出 subst c q 的等价表达式。 -/ private lemma supportEq_14 (c : γ → F) (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    subst c q = ∑ m ∈ q.support,
      C ((q.coeff m : F) * ∏ k, c k ^ m (Sum.inl k)) * ∏ i, X i ^ m (Sum.inr i) := by
  conv_lhs => rw [← support_sum_monomial_coeff q]
  simp only [subst, map_sum]
  exact Finset.sum_congr rfl fun m _ => monomialEqInl c m _
/-- 以 1 作为左端的上界。 -/ private lemma mvPolyLeOne_10 (v : AbsoluteValue F ℝ) (e : Fin s → ℕ) (α : Fin s →₀ ℕ) :
    v ((∏ i, X i ^ e i : MvPolynomial (Fin s) F).coeff α) ≤ 1 := by
  simp_rw [X_pow_eq_monomial]
  rw [← monomial_sum_one, coeff_monomial]
  split_ifs <;> simp
/-- 证明 v (n : F) ≤ n.natAbs。 -/ private lemma natAbsIsNonarchimedean_2 (v : AbsoluteValue F ℝ) (n : ℤ) : v (n : F) ≤ n.natAbs := by
  have hnatImpl : ∀ k : ℕ, v (k : F) ≤ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      exact (v.add_le _ _).trans (by simp [ih])
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using hnatImpl k
  · simpa using hnatImpl k
/-- 证明 v x ^ e ≤ max (v (x ^ g)) 1。 -/ private lemma powLeMax_6 (v : AbsoluteValue F ℝ) (x : F) {e g : ℕ} (he : e ≤ g) :
    v x ^ e ≤ max (v (x ^ g)) 1 := by
  rw [map_pow]
  rcases le_or_gt (v x) 1 with h | h
  · exact (pow_le_one₀ (v.nonneg x) h).trans (le_max_right _ _)
  · exact (pow_le_pow_right₀ h.le he).trans (le_max_left _ _)
/-- 估计系数的上界。 -/ private lemma coeffBound_3 (v : AbsoluteValue F ℝ) (c : γ → F) {g : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hq : q.totalDegree ≤ g) {m : γ ⊕ Fin s →₀ ℕ} (hm : m ∈ q.support) (α : Fin s →₀ ℕ) :
    v ((C ((q.coeff m : F) * ∏ k, c k ^ m (Sum.inl k)) * ∏ i, X i ^ m (Sum.inr i) :
      MvPolynomial (Fin s) F).coeff α) ≤ v (q.coeff m : F) * ∏ k, max (v (c k ^ g)) 1 := by
  have hdegAux : ∀ k, m (Sum.inl k) ≤ g := fun k =>
    (Finsupp.le_degree _ m).trans ((le_totalDegree hm).trans hq)
  have h1 := mvPolyLeOne_10 v (fun i => m (Sum.inr i)) α
  have h2 : v (∏ k, c k ^ m (Sum.inl k)) ≤ ∏ k, max (v (c k ^ g)) 1 := by
    rw [map_prod]
    gcongr with k
    rw [map_pow]
    exact powLeMax_6 v (c k) (hdegAux k)
  rw [coeff_C_mul, map_mul, map_mul]
  calc v (q.coeff m : F) * v (∏ k, c k ^ m (Sum.inl k)) * v ((∏ i, X i ^ m (Sum.inr i) :
        MvPolynomial (Fin s) F).coeff α)
      ≤ v (q.coeff m : F) * v (∏ k, c k ^ m (Sum.inl k)) * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h2 (v.nonneg _)
/-- 估计 max (v ((subst c q).coeff α)) 1 的上界。 -/ private lemma maxLeSupport (v : AbsoluteValue F ℝ) (c : γ → F) {g : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hq : BddDegA g q) (hq0Aux : q ≠ 0) (α : Fin s →₀ ℕ) :
    max (v ((subst c q).coeff α)) 1 ≤
      ((∑ m ∈ q.support, (q.coeff m).natAbs : ℕ) : ℝ) * ∏ k, max (v (c k ^ g)) 1 := by
  have hP : 1 ≤ ∏ k, max (v (c k ^ g)) 1 := Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  obtain ⟨m₀, hm₀⟩ : q.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr hq0Aux)
  have hS : (1 : ℝ) ≤ ((∑ m ∈ q.support, (q.coeff m).natAbs : ℕ) : ℝ) := by
    have : 1 ≤ (q.coeff m₀).natAbs := Int.natAbs_pos.mpr (mem_support_iff.mp hm₀)
    exact_mod_cast this.trans (Finset.single_le_sum (f := fun m => (q.coeff m).natAbs) (fun _ _ => Nat.zero_le _) hm₀)
  refine max_le ?_ (one_le_mul_of_one_le_of_one_le hS hP)
  rw [supportEq_14, coeff_sum]
  refine (v.sum_le _ _).trans ?_
  rw [Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun m hm => (coeffBound_3 v c hq.1 hm α).trans
    (mul_le_mul_of_nonneg_right (natAbsIsNonarchimedean_2 v _) (by positivity))
/-- 估计 max (v ((subst c q).coeff α)) 1 的上界。 -/ private lemma maxBound_24 (v : AbsoluteValue F ℝ) (hvAux : IsNonarchimedean v) (c : γ → F) {g : ℕ}
    {q : MvPolynomial (γ ⊕ Fin s) ℤ} (hq : q.totalDegree ≤ g) (α : Fin s →₀ ℕ) :
    max (v ((subst c q).coeff α)) 1 ≤ ∏ k, max (v (c k ^ g)) 1 := by
  have hP : 1 ≤ ∏ k, max (v (c k ^ g)) 1 := Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  refine max_le ?_ hP
  rw [supportEq_14, coeff_sum]
  rcases q.support.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty, map_zero]
    linarith
  refine (hvAux.apply_sum_le_sup h).trans (Finset.sup'_le _ _ fun m hm => ?_)
  refine (coeffBound_3 v c hq hm α).trans ?_
  have h1 : v (q.coeff m : F) ≤ 1 := hvAux.apply_intCast_le_one (by simp) (map_one v) (map_neg_eq_map v)
  calc _ ≤ 1 * ∏ k, max (v (c k ^ g)) 1 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := one_mul _
/-- 证明 (subst c q).totalDegree ≤ g。 -/ private lemma totalDegreeBound_2 (c : γ → F) {g : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ} (hq : q.totalDegree ≤ g) :
    (subst c q).totalDegree ≤ g := by
  rw [supportEq_14]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  simp only [totalDegree_X_pow]
  calc ∑ i, m (Sum.inr i) ≤ ∑ k, m (Sum.inl k) + ∑ i, m (Sum.inr i) := Nat.le_add_left _ _
    _ = m.degree := by rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
    _ ≤ g := (le_totalDegree hm).trans hq
variable [NumberField F]
/-- 证明关于支撑的条件。 -/ private lemma admissibleAbsValuesNonarchAbsVal_2 (x : F) :
    (fun v : AdmissibleAbsValues.nonarchAbsVal (K := F) ↦ v.val x ⊔ 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  refine Set.Finite.subset (AdmissibleAbsValues.hasFiniteMulSupport hx) fun v hvAux => ?_
  intro h
  simp [h] at hvAux
/-- 估计 mulHeight₁ x 的上界。 -/ private lemma mulHeightLeTotalWeight (x : F) (y : γ → F) (A : ℕ)
    (hExpBound_8 : ∀ v : AbsoluteValue F ℝ, max (v x) 1 ≤ A * ∏ k, max (v (y k)) 1)
    (hnon : ∀ v : AbsoluteValue F ℝ, IsNonarchimedean v → max (v x) 1 ≤ ∏ k, max (v (y k)) 1) :
    mulHeight₁ x ≤ A ^ totalWeight F * ∏ k, mulHeight₁ (y k) := by
  have hf := admissibleAbsValuesNonarchAbsVal_2 (F := F)
  simp only [Height.mulHeight₁_eq, Height.totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ (fun k _ => hf (y k)), ← Multiset.prod_map_prod, ← mul_assoc, ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact Multiset.prod_map_nonneg fun _ _ ↦ by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun v _ ↦ hExpBound_8 v
  · exact finprod_le_finprod₀ (hf x) (fun _ ↦ by positivity)
      (Function.HasFiniteMulSupport.prod (fun k => hf (y k)) _) <|
      fun v ↦ hnon v.1 (AdmissibleAbsValues.isNonarchimedean _ v.prop)
/-- 估计 ht ((subst c q).coeff α) 的上界。 -/ private lemma coeffLeNatDegree (c : γ → F) {g : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ} (hq : BddDegA g q) (hq0Aux : q ≠ 0)
    (α : Fin s →₀ ℕ) : ht ((subst c q).coeff α) ≤ (g + 1) * (1 + ∑ k, ht (c k)) := by
  set S : ℕ := ∑ m ∈ q.support, (q.coeff m).natAbs with hSdef
  obtain ⟨m₀, hm₀⟩ : q.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr hq0Aux)
  have hS1 : (1 : ℝ) ≤ S := by
    have : 1 ≤ (q.coeff m₀).natAbs := Int.natAbs_pos.mpr (mem_support_iff.mp hm₀)
    exact_mod_cast this.trans (Finset.single_le_sum (f := fun m => (q.coeff m).natAbs) (fun _ _ => Nat.zero_le _) hm₀)
  have hS2 : (S : ℝ) ≤ 2 ^ g := by exact_mod_cast hq.2
  have hmul := mulHeightLeTotalWeight ((subst c q).coeff α) (fun k => c k ^ g) S
    (fun v => maxLeSupport v c hq hq0Aux α) (fun v hvAux => maxBound_24 v hvAux c hq.1 α)
  have diffExp : logHeight₁ ((subst c q).coeff α) ≤
      totalWeight F * Real.log S + g * ∑ k, logHeight₁ (c k) := by
    rw [logHeight₁_eq_log_mulHeight₁]
    refine (Real.log_le_log (mulHeight₁_pos _) hmul).trans_eq ?_
    have hpos : ∀ k ∈ (Finset.univ : Finset γ), mulHeight₁ (c k ^ g) ≠ 0 := fun k _ => mulHeight₁_ne_zero _
    rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hpos), Real.log_pow, Real.log_prod hpos,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← logHeight₁_eq_log_mulHeight₁, logHeight₁_pow]
  have hLogBound_40 : Real.log S ≤ g := by
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      norm_num at this
      linarith
    calc Real.log S ≤ Real.log (2 ^ g) := Real.log_le_log (by linarith) hS2
      _ = g * Real.log 2 := Real.log_pow _ _
      _ ≤ g * 1 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = g := mul_one _
  rw [totalWeight_eq_finrank] at diffExp
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ ∑ k, logHeight₁ (c k) := Finset.sum_nonneg fun k _ => zero_le_logHeight₁ _
  have hsum : ∑ k, ht (c k) = (∑ k, logHeight₁ (c k)) / Module.finrank ℚ F := by
    simp only [ht, Finset.sum_div]
  rw [hsum, ht, div_le_iff₀ hd]
  have e : ((g : ℝ) + 1) * (1 + (∑ k, logHeight₁ (c k)) / Module.finrank ℚ F) * Module.finrank ℚ F =
      (g + 1) * (Module.finrank ℚ F + ∑ k, logHeight₁ (c k)) := by
    field_simp
  rw [e]
  have h3 : (Module.finrank ℚ F : ℝ) * Real.log S ≤ Module.finrank ℚ F * g :=
    mul_le_mul_of_nonneg_left hLogBound_40 hd.le
  nlinarith
end MapConstConstApplyTheory
/-- 证明条件 NumFieldMvPolyCond_13。 -/ theorem coeAevalEqEval : NumFieldMvPolyCond_13 := by
  intro g s F γ _ _ _ c q t hq hH hvAux
  have hq0Aux : q ≠ 0 := by
    rintro rfl
    exact hH (by simp [subst])
  refine ⟨subst c q, hH, MapConstConstApplyTheory.totalDegreeBound_2 c hq.1,
    fun α => MapConstConstApplyTheory.coeffLeNatDegree c hq hq0Aux α, ?_⟩
  rwa [← coe_aeval_eq_eval]
end Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
end
end

/- P.M76862 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
open Polynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.V.MvPolyPolyRootClsData Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond
namespace PolyMvPolyCond_3
variable {σ : Type}
/-- 证明 (1 : MvPolynomial σ ℤ) 满足规模界 g。 -/ theorem boundedDegreeMvPoly_2 (g : ℕ) : BddDegA g (1 : MvPolynomial σ ℤ) := by
  simpa using boundedDegreeMvPoly_4 (σ := σ) (g := g) (m := 1) (by simpa using Nat.one_le_two_pow)
/-- 证明 (P * z) 满足规模界 g。 -/ theorem boundedDegree_58 {g : ℕ} {P z : MvPolynomial σ ℤ} (hP : BddDegA g P) (hz : z = 0 ∨ z = 1) :
    BddDegA g (P * z) := by
  rcases hz with rfl | rfl
  · simpa using boundedDegreeMvPoly_3 (σ := σ) g
  · simpa using hP
/-- 证明 (sylvester f h m n i j) 满足规模界 g。 -/ theorem boundedDegreeSylvester {g m n : ℕ} {f h : Polynomial (MvPolynomial σ ℤ)} (hf : ∀ k, BddDegA g (f.coeff k))
    (hh : ∀ k, BddDegA g (h.coeff k)) (i j : Fin (m + n)) : BddDegA g (sylvester f h m n i j) := by
  unfold sylvester
  rw [Matrix.of_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.addCases_left]
    split_ifs
    · exact hh _
    · exact boundedDegreeMvPoly_3 g
  · rw [Fin.addCases_right]
    split_ifs
    · exact hf _
    · exact boundedDegreeMvPoly_3 g
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeCard_3 {g : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, BddDegA g (M i j)) (i j : τ) :
    BddDegA (Fintype.card τ * (g + Fintype.card τ)) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine boundedDegreeCard _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact boundedDegreeMvPoly_2 g
    · exact boundedDegreeMvPoly_3 g
  · exact hM k l
variable {γ ι K : Type} [Field K]
/-- 证明 W.natDegree 非零。 -/ theorem natDegreeNeZero {c : γ → K} {t : ι → K} {ϑ : K} {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)}
    (hW : W.Monic) (hEvalDerivationEqZero : evalDerivation c t ϑ W = 0) : W.natDegree ≠ 0 := by
  intro h
  rw [eq_one_of_monic_natDegree_zero hW h] at hEvalDerivationEqZero
  simp [evalDerivation] at hEvalDerivationEqZero
set_option synthInstance.maxHeartbeats 100000 in
/-- 证明左端非零。 -/ theorem resultantNeZero {c : γ → K} {t : ι → K} {ϑ : K} {W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)}
    (hW : W.Monic) (hEvalDerivationEqZero : evalDerivation c t ϑ W = 0) (hminAux : DegreeEvalDerivationCond c t ϑ W) (hb : evalDerivation c t ϑ b ≠ 0) :
    derivationAux_2 c t (resultant W b W.natDegree b.natDegree) ≠ 0 := by
  set N := W.natDegree
  set n := b.natDegree
  set φ := derivationAux_2 c t
  set φ' := φ.rangeRestrict
  set s := φ.range.subtype
  have hCardEqMulLeMulLeft : s.comp φ' = φ := RingHom.ext fun _ => rfl
  intro h0
  have hres : resultant (W.map φ') (b.map φ') N n = 0 := by
    rw [resultant_map_map]
    exact Subtype.ext h0
  obtain ⟨v, hv0Aux, hvAux⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hres
  have hf : (W.map φ').natDegree ≤ N := natDegree_map_le
  have hg : (b.map φ').natDegree ≤ n := natDegree_map_le
  set B₁ := ((degreeLT.basis φ.range N).prod (degreeLT.basis φ.range n)).reindex finSumFinEquiv
  set B₂ := degreeLT.basis φ.range (N + n)
  set L := sylvesterMap (W.map φ') (b.map φ') hf hg
  set Y := B₁.equivFun.symm v
  have hY : L Y = 0 := by
    apply B₂.repr.injective
    rw [map_zero]
    ext i
    have := congrFun (LinearMap.toMatrix_mulVec_repr B₁ B₂ L Y) i
    rw [toMatrix_sylvesterMap'] at this
    rw [← this]
    have hv' : (B₁.repr Y : Fin (N + n) → φ.range) = v := by
      rw [← Module.Basis.equivFun_apply]
      exact B₁.equivFun.apply_symm_apply v
    rw [hv', hvAux]
    rfl
  have aevalEqEvalEval : W.map φ' * (Y.2 : Polynomial φ.range) + b.map φ' * (Y.1 : Polynomial φ.range) = 0 := by
    simpa [L] using congrArg Subtype.val hY
  have htRank := congrArg (fun p => (p.map s).eval ϑ) aevalEqEvalEval
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, hCardEqMulLeMulLeft, eval_add, eval_mul, eval_map,
    Polynomial.map_zero, eval_zero] at htRank
  have hEvalEq_28 : W.eval₂ φ ϑ = 0 := hEvalDerivationEqZero
  have hb' : b.eval₂ φ ϑ ≠ 0 := hb
  rw [hEvalEq_28, zero_mul, zero_add] at htRank
  have hr : ((Y.1 : Polynomial φ.range).map s).eval ϑ = 0 := by
    rw [eval_map]
    exact (mul_eq_zero.1 htRank).resolve_left hb'
  obtain ⟨a, ha, hasAux⟩ := exists_support_eq_of_mem_lifts
    (lifts_iff_coeff_lifts _ |>.2 fun k => φ.rangeRestrict_surjective _ : (Y.1 : Polynomial φ.range) ∈ lifts φ')
  have hdegAux : a.degree < W.degree := by
    have h1 : (Y.1 : Polynomial φ.range).degree < N := mem_degreeLT.1 Y.1.2
    rw [degree_eq_natDegree hW.ne_zero]
    unfold degree
    rw [hasAux]
    exact h1
  have hSingleEqDivisibility : evalDerivation c t ϑ a = 0 := by
    change a.eval₂ φ ϑ = 0
    rw [← eval_map, ← hCardEqMulLeMulLeft, ← Polynomial.map_map, ha]
    exact hr
  have hHahnSeriesEq : (Y.1 : Polynomial φ.range) = 0 := by
    ext k
    rw [← ha, coeff_map, coeff_zero]
    exact (hminAux a hdegAux hSingleEqDivisibility k).trans (ZeroMemClass.coe_zero _).symm
  have hOneEq_12 : (Y.2 : Polynomial φ.range) = 0 := by
    rw [hHahnSeriesEq, mul_zero, add_zero] at aevalEqEvalEval
    exact ((hW.map φ').mul_right_eq_zero_iff).1 aevalEqEvalEval
  apply hv0Aux
  have hY0Aux : Y = 0 := Prod.ext (Subtype.ext hHahnSeriesEq) (Subtype.ext hOneEq_12)
  have : B₁.equivFun Y = v := B₁.equivFun.apply_symm_apply v
  rw [← this, hY0Aux, map_zero]
/-- 选取 p 等，使所列约束同时成立。 -/ theorem natDegreeEqResultant {g : ℕ} {W b : Polynomial (MvPolynomial σ ℤ)} (hN : W.natDegree ≠ 0)
    (hW : ∀ k, BddDegA g (W.coeff k)) (hb : ∀ k, BddDegA g (b.coeff k)) :
    ∃ p r : Polynomial (MvPolynomial σ ℤ), r.natDegree ≤ W.natDegree ∧
      (∀ k, BddDegA ((W.natDegree + b.natDegree) * (g + (W.natDegree + b.natDegree)) +
        (W.natDegree + b.natDegree) + (W.natDegree + b.natDegree)) (r.coeff k)) ∧
      W * p + b * r = C (resultant W b W.natDegree b.natDegree) := by
  set N := W.natDegree
  set n := b.natDegree
  have H : N ≠ 0 ∨ n ≠ 0 := Or.inl hN
  set v : (MvPolynomial σ ℤ)[X]_(N + n) := ⟨1, by simpa [Polynomial.mem_degreeLT,
    ← Nat.cast_add, Nat.pos_iff_ne_zero, not_and_or, -not_and] using H⟩
  set Y := adjSylvester (m := N) (n := n) W b v
  have key : (sylvesterMap W b le_rfl le_rfl Y).1 = _ :=
    congrArg (fun z => (z v).1) (sylveserMap_comp_adjSylvester W b (m := N) (n := n) le_rfl le_rfl)
  refine ⟨Y.2, Y.1, natDegree_le_of_degree_le (mem_degreeLT.1 Y.1.2).le, fun k => ?_,
    by simpa [Algebra.smul_def, v] using key⟩
  set A := (sylvester W b N n).adjugate
  set B₁ := ((degreeLT.basis (MvPolynomial σ ℤ) N).prod (degreeLT.basis (MvPolynomial σ ℤ) n)).reindex
    finSumFinEquiv
  set B₂ := degreeLT.basis (MvPolynomial σ ℤ) (N + n)
  have hA : ∀ i j, BddDegA ((N + n) * (g + (N + n))) (A i j) := fun i j => by
    simpa using boundedDegreeCard_3 _ (boundedDegreeSylvester (m := N) (n := n) hW hb) i j
  have h01Aux : ∀ i, B₂.repr v i = 0 ∨ B₂.repr v i = 1 := fun i => by
    rw [degreeLT.basis_repr, coeff_one]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hx : ∀ j, BddDegA ((N + n) * (g + (N + n)) + (N + n)) (Matrix.mulVec A (B₂.repr v) j) := fun j => by
    simpa [Matrix.mulVec, dotProduct] using
      boundedDegreeMembership_2 Finset.univ _ fun i _ => boundedDegree_58 (hA j i) (h01Aux i)
  have hz : ∀ j, ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k = 0 ∨
      ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k = 1 := fun j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [show B₁ (Fin.castAdd n i) = _ from degreeLT.basisProd_castAdd (R := MvPolynomial σ ℤ) N n i,
        degreeLT.basis_val, coeff_X_pow]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rw [show B₁ (Fin.natAdd N i) = _ from degreeLT.basisProd_natAdd (R := MvPolynomial σ ℤ) N n i]
      exact Or.inl (by simp)
  have hY : (Y.1 : Polynomial (MvPolynomial σ ℤ)).coeff k =
      ∑ j, Matrix.mulVec A (B₂.repr v) j * ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k := by
    simp only [Y, adjSylvester, Matrix.toLin_apply, Prod.fst_sum, Prod.smul_fst, Submodule.coe_sum,
      Submodule.coe_smul, finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]
    rfl
  rw [hY]
  simpa using boundedDegreeMembership_2 Finset.univ _ fun j _ => boundedDegree_58 (hx j) (hz j)
/-- 证明 (g + 2) ^ 3 ≤ G' g。 -/ theorem cardLeAnalyticAt {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (g : ℕ) : (g + 2) ^ 3 ≤ G' g := by
  have hcastAux : (g + 2) ^ 3 ≤ arithmeticAux a g := by
    unfold arithmeticAux
    calc (g + 2) ^ 3 ≤ (a + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 :=
        Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  have hG : ∀ x, x ≤ G x := fun x => by
    refine le_trans ?_ (h.1.2 x)
    unfold arithmeticAux
    calc x ≤ a + x + 2 := by omega
      _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
  have hitAux : ∀ k, g ≤ G^[k] g := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG _)
  have h9Aux : G g ≤ G^[9] g := by
    rw [show 9 = 8 + 1 from rfl, Function.iterate_succ_apply']
    exact h.1.1 (hitAux 8)
  exact hcastAux.trans ((h.1.2 g).trans (h9Aux.trans (h.2 g)))
end PolyMvPolyCond_3
open PolyMvPolyCond_3 in
/-- 证明条件 ArithVariantsCond_14。 -/ theorem hstepNatDegree : ArithVariantsCond_14 := by
  intro a G G' hstepA g K γ ι _ c t ϑ W b hW hTotalDegreeLeG hbg hEvalDerivationEqZero hminAux hb
  have hN := natDegreeNeZero hW hEvalDerivationEqZero
  obtain ⟨p, r, hr, hrc, hidAux⟩ := natDegreeEqResultant hN hTotalDegreeLeG.2 hbg.2
  have hs : W.natDegree + b.natDegree ≤ 2 * g := by
    have := hTotalDegreeLeG.1
    have := hbg.1
    omega
  have toIntegerAux := cardLeAnalyticAt hstepA g
  set s := W.natDegree + b.natDegree
  have hsize : s * (g + s) + s + s ≤ G' g := by
    refine le_trans ?_ toIntegerAux
    have h1 := Nat.mul_le_mul hs (Nat.add_le_add_left hs g)
    have h2 : 2 * g * (g + 2 * g) + 2 * g + 2 * g ≤ (g + 2) ^ 3 := by ring_nf; nlinarith
    omega
  refine ⟨resultant W b W.natDegree b.natDegree, r, ?_, ⟨?_, fun k => boundedDegree hsize (hrc k)⟩,
    resultantNeZero hW hEvalDerivationEqZero hminAux hb, ?_⟩
  · refine boundedDegree (le_trans (by omega : s * (g + s) ≤ s * (g + s) + s + s) hsize) ?_
    unfold resultant
    simpa [s] using boundedDegreeCard _ (boundedDegreeSylvester (m := W.natDegree) (n := b.natDegree) hTotalDegreeLeG.2 hbg.2)
  · have := hTotalDegreeLeG.1
    have : g ≤ (g + 2) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    omega
  · have h := congrArg (eval₂ (derivationAux_2 c t) ϑ) hidAux
    simp only [eval₂_add, eval₂_mul, eval₂_C] at h
    unfold evalDerivation at hEvalDerivationEqZero ⊢
    rw [hEvalDerivationEqZero, zero_mul, zero_add] at h
    rw [← h, mul_comm]
end Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
end
end

/- P.M83022 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
open AbcStatement NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
namespace NumFieldPolyCond
variable {F : Type} [Field F] [NumberField F]
/-- 化简左端为 0。 -/ theorem valueEqZero_339 : logHeight (![0, 1, -1] : Fin 3 → F) = 0 := by
  rw [logHeight_cons_zero, logHeight_swap, ← logHeight₁_eq_logHeight, logHeight₁_neg, logHeight₁_one]
/-- 化简左端为 a ^ k。 -/ theorem prodEqPow {M : Type} [CommMonoid M] (a : M) {k g : ℕ} (hk : k ≤ g) :
    ∏ i : Fin g, (if (i : ℕ) < k then a else 1) = a ^ k := by
  rw [Fin.prod_univ_eq_prod_range (fun i => if i < k then a else 1) g, Finset.prod_ite, Finset.prod_const_one,
    mul_one, Finset.prod_const]
  have h : (Finset.range g).filter (· < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h, Finset.card_range]
/-- 以 g * ∑ l, logHeight₁ (w l) 作为对数高度的上界。 -/ theorem logHeightBound_15 {τ ι : Type} [Fintype τ] [Fintype ι] (w : τ → F) (g : ℕ) (m : ι → τ →₀ ℕ)
    (hm : ∀ i l, m i l ≤ g) :
    logHeight (fun o : Option ι => o.elim 1 fun i => ∏ l, w l ^ m i l) ≤ g * ∑ l, logHeight₁ (w l) := by
  classical
  let x : τ × Fin g → Fin 2 → F := fun a => ![w a.1, 1]
  let f : Option ι → τ × Fin g → Fin 2 :=
    fun o => o.elim (fun _ => 1) fun i a => if (a.2 : ℕ) < m i a.1 then 0 else 1
  have hx : ∀ a, x a ≠ 0 := fun a h => one_ne_zero (congrFun h 1)
  have he : (fun o : Option ι => o.elim 1 fun i => ∏ l, w l ^ m i l) =
      (fun I : τ × Fin g → Fin 2 => ∏ a, x a (I a)) ∘ f := by
    funext o
    cases o with
    | none => simp [x, f]
    | some i =>
      simp only [Function.comp_apply, Option.elim_some, f, x, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← prodEqPow (w l) (hm i l)]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> simp
  rw [he]
  refine (logHeight_comp_le _ _).trans (le_of_eq ?_)
  rw [logHeight_fun_prod_eq hx, Fintype.sum_prod_type]
  simp [x, ← logHeight₁_eq_logHeight, Finset.mul_sum]
/-- 估计 logHeight₁ (aeval w P) 的上界。 -/ theorem logHeightLeFinrank_7 {τ : Type} [Fintype τ] (w : τ → F) {g : ℕ} {P : MvPolynomial τ ℤ}
    (hP : BddDegA g P) :
    logHeight₁ (aeval w P) ≤ finrank ℚ F * ((g + 1) * Real.log 2) + g * ∑ l, logHeight₁ (w l) := by
  classical
  let v : Option (Σ m : P.support, Fin (P.coeff m).natAbs) → F :=
    fun o => o.elim 1 fun i => ∏ l, w l ^ (i.1 : τ →₀ ℕ) l
  let c : Fin 2 × Option (Σ m : P.support, Fin (P.coeff m).natAbs) → Fin 3 := fun mulEq_23 =>
    mulEq_23.2.elim (if mulEq_23.1 = 0 then 0 else 1) fun i => if mulEq_23.1 = 0 then (if 0 < P.coeff i.1 then 1 else 2) else 0
  let A := (![0, 1, -1] : Fin 3 → F) ∘ c
  have hA : logHeight A ≤ 0 := (logHeight_comp_le _ _).trans (valueEqZero_339 (F := F)).le
  have hdegAux (i : Σ m : P.support, Fin (P.coeff m).natAbs) (l : τ) : (i.1 : τ →₀ ℕ) l ≤ g :=
    ((Finsupp.le_degree l (i.1 : τ →₀ ℕ)).trans (le_totalDegree i.1.2)).trans hP.1
  have hvAux : logHeight v ≤ g * ∑ l, logHeight₁ (w l) := logHeightBound_15 w g _ hdegAux
  have htermA (m : τ →₀ ℕ) (hm : m ∈ P.support) :
      (P.coeff m).natAbs • ((if 0 < P.coeff m then (1 : F) else -1) * ∏ l, w l ^ m l) =
        (P.coeff m : F) * ∏ l, w l ^ m l := by
    rw [nsmul_eq_mul, ← mul_assoc, Nat.cast_natAbs]
    have h0 : P.coeff m ≠ 0 := mem_support_iff.mp hm
    split_ifs with h
    · rw [abs_of_pos h, mul_one]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) h0), Int.cast_neg, neg_mul_neg, mul_one]
  have hsum : aeval w P = ∑ m ∈ P.support, (P.coeff m : F) * ∏ l, w l ^ m l := by
    simp [aeval_def, eval₂_eq']
  have hAv : (fun j => ∑ i, A (j, i) * v i) = ![aeval w P, 1] := by
    funext j
    fin_cases j
    · simp only [Fintype.sum_option, Fintype.sum_sigma, A, c, v, Function.comp_apply]
      simp [hsum, ← Finset.sum_coe_sort P.support]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← htermA i i.2]
      split_ifs <;> simp
    · simp [Fintype.sum_option, A, c, v]
  have hcard : Real.log (Nat.card (Option (Σ m : P.support, Fin (P.coeff m).natAbs))) ≤ (g + 1) * Real.log 2 := by
    have h1 : Nat.card (Option (Σ m : P.support, Fin (P.coeff m).natAbs)) ≤ 2 ^ (g + 1) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [Finset.sum_coe_sort P.support fun m => (P.coeff m).natAbs, pow_succ]
      have := hP.2
      have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
      omega
    rw [show ((g : ℝ) + 1) * Real.log 2 = Real.log (2 ^ (g + 1)) by rw [Real.log_pow]; push_cast; ring]
    exact Real.log_le_log (by exact_mod_cast Nat.card_pos) (by exact_mod_cast h1)
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  rw [logHeight₁_eq_logHeight, ← hAv]
  refine (logHeight_linearMap_apply_le A v).trans ?_
  rw [totalWeight_eq_finrank]
  nlinarith [mul_le_mul_of_nonneg_left hcard hd]
/-- 证明 2 * (g + 1) ^ 2 + 1 ≤ G' g。 -/ theorem logBd5 {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (g : ℕ) : 2 * (g + 1) ^ 2 + 1 ≤ G' g := by
  have he : 3 ≤ (a + 10) ^ 2 := (by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  have hf (b : ℕ) : (a + b + 2) ^ (a + 10) ^ 2 ≤ G b := by
    have := h.1.2 b
    rwa [arithmeticAux] at this
  have hcastAux : (g + 2) ^ 3 ≤ G g :=
    ((Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) he)).trans (hf g)
  have hidAux : id ≤ G := fun b =>
    (Nat.le_add_left b (a + 2)).trans ((Nat.le_self_pow (by positivity) _).trans (by simpa [add_assoc, add_comm, add_left_comm] using hf b))
  have hG : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le hidAux 8 (G g)
  have hc : 2 * (g + 1) ^ 2 + 1 ≤ (g + 2) ^ 3 := by
    rw [show (g + 2) ^ 3 = g ^ 3 + 6 * g ^ 2 + 12 * g + 8 by ring, show (g + 1) ^ 2 = g ^ 2 + 2 * g + 1 by ring]
    omega
  exact hc.trans (hcastAux.trans (hG.trans (h.2 g)))
end NumFieldPolyCond
open NumFieldPolyCond in
/-- 证明条件 LangCond_8。 -/ theorem langCond_3 : LangCond_8 := by
  intro a G G' hstepA g F τ _ _ _ w x R hR ⟨k, hk⟩ hx
  obtain ⟨p, hSpanEq⟩ : ∃ p : Polynomial F, p = R.map (aeval w).toRingHom := ⟨_, rfl⟩
  have hcoeff : ∀ j, p.coeff j = aeval w (R.coeff j) := fun j => by
    rw [hSpanEq, Polynomial.coeff_map]
    rfl
  have hp : p ≠ 0 := fun h => hk (by rw [← hcoeff, h, Polynomial.coeff_zero])
  have hpx : p.eval x = 0 := by
    rw [hSpanEq, Polynomial.eval_map]
    exact hx
  have hdegAux : p.natDegree ≤ g := by
    rw [hSpanEq]
    exact Polynomial.natDegree_map_le.trans hR.1
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hH : ∑ l, logHeight₁ (w l) = (finrank ℚ F : ℝ) * ∑ l, ht (w l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [ht]
    field_simp
  have hS : 0 ≤ ∑ l, ht (w l) := Finset.sum_nonneg fun l _ => div_nonneg (zero_le_logHeight₁ _) hd.le
  set d : ℝ := (finrank ℚ F : ℝ)
  set S := ∑ l, ht (w l)
  have hL : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hL1Aux : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  set B := d * ((g + 1) * Real.log 2) + g * (d * S)
  have hvalAux : ∀ j, logHeight₁ (p.coeff j) ≤ B := fun j => by
    have h := logHeightLeFinrank_7 w (hR.2 j)
    rw [hH] at h
    rw [hcoeff]
    exact h
  have hquot : ∀ j, logHeight₁ (p.coeff j / p.leadingCoeff) ≤ 2 * B := fun j => by
    rw [div_eq_mul_inv]
    refine (logHeight₁_mul_le _ _).trans ?_
    rw [logHeight₁_inv]
    have h2 : logHeight₁ p.leadingCoeff ≤ B := hvalAux p.natDegree
    linarith [hvalAux j]
  have hB : 0 ≤ B := by positivity
  have hsum : ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff) ≤ (g + 1) * (2 * B) := by
    calc ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff)
        ≤ ∑ _e : Fin (p.natDegree + 1), 2 * B := Finset.sum_le_sum fun e _ => hquot e
      _ = (p.natDegree + 1) * (2 * B) := by simp
      _ ≤ (g + 1) * (2 * B) := by
          gcongr
  have oneLeExpExp := Arithmetic.V.BddDegA.leadingCoeffPoly F p x hp hpx
  have hcoAux := Arithmetic.V.BddDegA.ExplicitInequalities.LangCond.logHeightLeNatDegree p hp
  have hc : (2 * ((g : ℝ) + 1) ^ 2 + 1) ≤ G' g := by exact_mod_cast logBd5 hstepA g
  show logHeight₁ x / d ≤ _
  rw [div_le_iff₀ hd]
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have key : (g + 1) * (2 * B) + d * Real.log 2 ≤ (2 * ((g : ℝ) + 1) ^ 2 + 1) * (1 + S) * d := by
    simp only [B]
    have h1 : (g : ℝ) * S ≤ (g + 1) * S := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hL1Aux hd.le, mul_nonneg hd.le hS, mul_nonneg hg hS,
      mul_nonneg (mul_nonneg hd.le hS) hg, mul_nonneg hd.le hL, mul_nonneg (mul_nonneg hd.le hL) hg,
      mul_nonneg (mul_nonneg (mul_nonneg hd.le hL) hg) hg, mul_nonneg (mul_nonneg (mul_nonneg hd.le hS) hg) hg]
  calc logHeight₁ x ≤ (g + 1) * (2 * B) + d * Real.log 2 := by linarith
    _ ≤ (2 * ((g : ℝ) + 1) ^ 2 + 1) * (1 + S) * d := key
    _ ≤ G' g * (1 + S) * d := by gcongr
end Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
end
end

/- P.M45523 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
open MvPolynomial Matrix Arithmetic.V Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst CharZeroPointCond)
open Arithmetic.V.EffectiveLogDerivatives (SubmonoidEtaleCoordinatesIsOpenData)
namespace PrimeWittVectorCond
/-- 用多项式取值定义 matrixDependent。 -/ def matrixDependent {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) : Matrix {l // l ∉ T} {l // l ∉ T} F :=
  Matrix.of fun i j => aeval x (pderiv (j : ι) (ρ i))
/-- 给出 ∑ l, v l * a l 的等价表达式。 -/ theorem sumEq_39 {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] (T : Finset ι) (v a : ι → K)
    (hvAux : ∀ l ∈ T, v l = 0) : ∑ l, v l * a l = ∑ l : {l // l ∉ T}, v l * a l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T), Finset.sum_eq_zero (fun l _ => by rw [hvAux l l.2, zero_mul]),
    zero_add]
/-- 证明两组条件等价。 -/ theorem aevalIff_34 {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) :
    AevalPderivCond T ρ x ↔ (∀ i ∉ T, aeval x (ρ i) = 0) ∧ (matrixDependent T ρ x).det ≠ 0 := by
  have key : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → ∀ i : {l // l ∉ T},
      ∑ l, v l * aeval x (pderiv l (ρ i)) = (matrixDependent T ρ x *ᵥ fun l => v l) i := by
    intro v hvAux i
    rw [sumEq_39 T v _ hvAux]
    simp only [matrixDependent, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine and_congr_right fun _ => ⟨fun h hdetAux => ?_, fun hdetAux v hvAux hrows => ?_⟩
  · obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetAux
    set v : ι → F := fun l => if hl : l ∈ T then 0 else w ⟨l, hl⟩
    have hvT : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have hvw : (fun l : {l // l ∉ T} => v l) = w := funext fun l => by simp [v, l.2]
    have hvAux : v = 0 := h v hvT fun i hi => by rw [key v hvT ⟨i, hi⟩, hvw, hw]; rfl
    exact hw0 (funext fun j => by simpa [v, j.2] using congrFun hvAux j)
  · have hw : (matrixDependent T ρ x *ᵥ fun l => v l) = 0 := funext fun i => by rw [← key v hvAux i]; exact hrows i i.2
    have hw0 : (fun l : {l // l ∉ T} => v l) = 0 := by
      by_contra hNeA
      exact hdetAux (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hNeA, hw⟩)
    funext l
    by_cases hl : l ∈ T
    · exact hvAux l hl
    · exact congrFun hw0 ⟨l, hl⟩
/-- 给出 aeval x (subst p f) 的等价表达式。 -/ theorem aevalEq_15 {π ι K : Type} [CommRing K] (p : π → K) (x : ι → K) (f : MvPolynomial (π ⊕ ι) ℤ) :
    aeval x (subst p f) = aeval (Sum.elim p x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => simp only [subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp
/-- 给出 subst (algebraMap F K ∘ c) f 的等价表达式。 -/ theorem algebraMapEqMvPoly {π ι F K : Type} [CommRing F] [CommRing K] [Algebra F K] (c : π → F)
    (f : MvPolynomial (π ⊕ ι) ℤ) : subst (algebraMap F K ∘ c) f = map (algebraMap F K) (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => simp only [subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp
/-- 证明 aeval x' P ∈ z.A 等条件。 -/ theorem mvPolyEq_16 {F K ι : Type} [Field F] [Field K] [Algebra F K] (z : PtA K F) (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (P : MvPolynomial ι F) :
    aeval x' P ∈ z.A ∧ z.val (aeval x' P) = aeval x P := by
  have hvalAux : ∀ a : z.A, z.val a = z.φ a := fun a => by simp [PtA.val]
  let ev : MvPolynomial ι F →+* z.A :=
    eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hc f).1) fun l => ⟨x' l, (hx' l).1⟩
  have h1 : z.A.subtype.comp ev = (aeval x').toRingHom := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp [ev]
  have h2 : z.φ.comp ev = (aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro f
      rw [RingHom.comp_apply, ← hvalAux]
      simpa [ev] using (hc f).2
    · intro l
      rw [RingHom.comp_apply, ← hvalAux]
      simpa [ev] using (hx' l).2
  have e1 : (ev P : K) = aeval x' P := DFunLike.congr_fun h1 P
  have e2 : z.φ (ev P) = aeval x P := DFunLike.congr_fun h2 P
  rw [← e1, hvalAux, e2]
  exact ⟨(ev P).2, rfl⟩
/-- 取值为 ⟨⊤, (⊤ : Subring F).subtype⟩。 -/ def pointAux_4 (F : Type) [Field F] : PtA F F := ⟨⊤, (⊤ : Subring F).subtype⟩
/-- 证明 (pointAux_4 F).val f = f。 -/ theorem pointEqF {F : Type} [Field F] (f : F) : (pointAux_4 F).val f = f := by
  unfold PtA.val
  split_ifs with h
  · rfl
  · exact (h (Subring.mem_top f)).elim
/-- 化简左端为 ⊤。 -/ theorem subfieldEqTop_2 (F : Type) [Field F] : Subfield.closure ((pointAux_4 F).A : Set F) = ⊤ := by
  simp [pointAux_4]
/-- 证明条件 AevalPderivCond。 -/ theorem algebraMapGt_3 {F K γ ι : Type} [Fintype ι] [DecidableEq ι] [Field F] [Field K] [Algebra F K] (z : PtA K F)
    {T : Finset ι} (c : γ → F) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l)
    (hzeroA : ∀ i ∉ T, aeval (Sum.elim (algebraMap F K ∘ c) x') (ρ i) = 0)
    (hx : AevalPderivCond T (fun i => subst c (ρ i)) x) :
    AevalPderivCond T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' := by
  rw [aevalIff_34] at hx ⊢
  refine ⟨fun i hi => by rw [aevalEq_15]; exact hzeroA i hi, fun h => hx.2 ?_⟩
  let Q : Matrix {l // l ∉ T} {l // l ∉ T} (MvPolynomial ι F) :=
    Matrix.of fun i j => pderiv (j : ι) (subst c (ρ i))
  have hJ' : matrixDependent T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' = (aeval x').mapMatrix Q := by
    ext i j
    simp [matrixDependent, Q, algebraMapEqMvPoly, pderiv_map, aeval_map_algebraMap]
  have hJA : matrixDependent T (fun i => subst c (ρ i)) x = (aeval x).mapMatrix Q := by
    ext i j
    simp [matrixDependent, Q]
  rw [hJ', ← AlgHom.map_det] at h
  rw [hJA, ← AlgHom.map_det, ← (mvPolyEq_16 z x x' hc hx' Q.det).2, h]
  simp only [PtA.val, zero_mem, dite_true]
  exact z.φ.map_zero
end PrimeWittVectorCond
/-- 证明条件 NumFieldMvPolyCond_25。 -/ theorem hliftHcomp : NumFieldMvPolyCond_25 := by
  intro hlift F γ ι s _ _ _ c e ρ x hx
  classical
  have hcomp : (PrimeWittVectorCond.pointAux_4 F).val ∘ c = c := funext fun k => PrimeWittVectorCond.pointEqF (c k)
  obtain ⟨K, kappa3, hHconstHcoord, x', z, hloc, hconst, hcoord, hzeroA, hind, -⟩ :=
    hlift F F γ ι (PrimeWittVectorCond.pointAux_4 F) c (Finset.univ.map e) ρ x (fun _ => Subring.mem_top _)
      (PrimeWittVectorCond.subfieldEqTop_2 F) (by rwa [hcomp])
  have hconst' : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f := fun f => by
    simpa [PrimeWittVectorCond.pointEqF] using hconst f (Subring.mem_top _)
  have hetale := PrimeWittVectorCond.algebraMapGt_3 z c ρ x x' hconst' hcoord hzeroA hx
  let g : Fin s → Finset.univ.map e := fun k => ⟨e k, Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
  have linearIndependentAux_55 := hind.comp g fun a b hab => e.injective (congrArg Subtype.val hab)
  have hfunAux : (fun t : Finset.univ.map e => x' t) ∘ g = x' ∘ e := rfl
  rw [hfunAux] at linearIndependentAux_55
  exact ⟨K, kappa3, hHconstHcoord, x', z, hloc, hconst', hcoord, hetale, linearIndependentAux_55⟩
end Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
end
end

/- P.M01832 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
namespace CharZeroMvPolyCond_21
/-- 证明 w = 0。 -/ theorem wEqZero_3 {ι K L : Type} [Fintype ι] [Field K] [Field L] (ψ : K →+* L) (T : Finset ι)
    (A : ι → ι → K) (hA : ∀ v : ι → K, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * A i l = 0) → v = 0)
    (w : ι → L) (hT : ∀ l ∈ T, w l = 0) (hw : ∀ i ∉ T, ∑ l, w l * ψ (A i l) = 0) : w = 0 := by
  classical
  have hsum : ∀ {R : Type} [CommRing R] (u c : ι → R), (∀ l ∈ T, u l = 0) →
      ∑ l, u l * c l = ∑ l : {l // l ∉ T}, u l * c l := by
    intro R _ u c hu
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T)]
    rw [Finset.sum_eq_zero (fun l _ => by rw [hu l l.2, zero_mul]), zero_add]
  let B : Matrix {l // l ∉ T} {l // l ∉ T} K := fun i l => A i l
  have hB : B.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hu0
    let v : ι → K := fun l => if h : l ∈ T then 0 else u ⟨l, h⟩
    have hvT : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have hvAux := hA v hvT fun i hi => by
      rw [hsum v _ hvT]
      have := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, B, mul_comm]
    funext l
    have := congrFun hvAux l
    simpa [v, l.2] using this
  have hB' : (B.map ψ).det ≠ 0 := by
    rw [show B.map ψ = ψ.mapMatrix B from rfl, ← RingHom.map_det]
    exact (map_ne_zero ψ).2 hB
  have hu : (fun l : {l // l ∉ T} => w l) = 0 := by
    by_contra hNeA
    refine hB' (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hNeA, ?_⟩)
    funext i
    have := hw i i.2
    rw [hsum w _ hT] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  funext l
  by_cases hl : l ∈ T
  · exact hT l hl
  · exact congrFun hu ⟨l, hl⟩
/-- 给出 subst p (rename (Sum.map id f) P) 的等价表达式。 -/ theorem renameEq_6 {π σ τ F : Type} [CommRing F] (p : π → F) (f : σ → τ) (P : MvPolynomial (π ⊕ σ) ℤ) :
    subst p (rename (Sum.map id f) P) = rename f (subst p P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [subst]
  | add P Q hP hQ => simp_all [subst]
  | mul_X P i hP => cases i <;> simp_all [subst]
/-- 化简左端为 0。 -/ theorem valueEqZero_1281 {σ τ R : Type} [CommRing R] (l : σ) (q : MvPolynomial τ R) :
    pderiv (Sum.inl l) (rename (Sum.inr : τ → σ ⊕ τ) q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]
end CharZeroMvPolyCond_21
open CharZeroMvPolyCond_21 in
/-- 证明条件 MonotoneCondCond_3。 -/ theorem fractionRingMvPoly_2 : MonotoneCondCond_3 := by
  intro a G hG hE g s F K γ ι _ _ _ _ _ _ c e ρ x hι hρ hx
  classical
  let L := FractionRing (MvPolynomial ι K)
  let Φ : MvPolynomial ι K →ₐ[F] L := IsScalarTower.toAlgHom F (MvPolynomial ι K) L
  have hΦ : Function.Injective Φ := IsFractionRing.injective (MvPolynomial ι K) L
  let ψ : K →ₐ[F] L := Φ.comp (IsScalarTower.toAlgHom F K (MvPolynomial ι K))
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let E : ι ⊕ Fin s ↪ ι ⊕ ι := Function.Embedding.sumMap (Function.Embedding.refl ι) e
  let T : Finset (ι ⊕ ι) := Finset.univ.map E
  let ρ' : ι ⊕ ι → MvPolynomial (γ ⊕ (ι ⊕ ι)) ℤ := Sum.elim 0 fun i => rename (Sum.map id Sum.inr) (ρ i)
  let h : MvPolynomial (γ ⊕ (ι ⊕ ι)) ℤ := ∑ l, X (Sum.inr (Sum.inl l)) * X (Sum.inr (Sum.inr l))
  let x' : ι ⊕ ι → L := fun y => Φ (Sum.elim X (fun l => C (x l)) y)
  have hcastAux : a + g + 2 ≤ G g := by
    refine le_trans ?_ (hG.2 g)
    unfold arithmeticAux
    calc a + g + 2 = (a + g + 2) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega))
  have hLamBd4 : ∀ i, BddDegA (G g) (ρ' i) := by
    rintro (i | i)
    · exact boundedDegreeMvPoly_3 _
    · exact boundedDegree (by omega) (boundedDegreeRename (hρ i) _)
  have hh : BddDegA (G g) h := by
    refine boundedDegree ?_ (boundedDegreeMembership_2 Finset.univ _ fun l _ => boundedDegree_3 (boundedDegreeMvPoly _) (boundedDegreeMvPoly _))
    rw [Finset.card_univ]
    omega
  have hinl : ∀ l, Sum.inl l ∈ T := fun l => Finset.mem_map_of_mem E (Finset.mem_univ (Sum.inl l))
  have hinr : ∀ i, Sum.inr i ∈ T ↔ i ∈ Finset.univ.map e := by
    intro i
    constructor
    · intro hi
      obtain ⟨y, -, hy⟩ := Finset.mem_map.1 hi
      rcases y with l | j
      · exact absurd hy (by simp [E])
      · have hj : e j = i := Sum.inr_injective hy
        exact hj ▸ Finset.mem_map_of_mem e (Finset.mem_univ j)
    · intro hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
      exact Finset.mem_map_of_mem E (Finset.mem_univ (Sum.inr j))
  have hxr : ∀ q : MvPolynomial ι F, aeval (fun l => x' (Sum.inr l)) q = ψ (aeval x q) := by
    intro q
    rw [comp_aeval_apply]
    rfl
  have hx' : AevalPderivCond T (fun i => subst c (ρ' i)) x' := by
    constructor
    · rintro (l | i) hi
      · exact absurd (hinl l) hi
      · simp only [ρ', Sum.elim_inr]
        rw [renameEq_6, aeval_rename]
        change aeval (fun l => x' (Sum.inr l)) _ = 0
        rw [hxr, hx.1 i (fun hm => hi ((hinr i).2 hm)), map_zero]
    · intro v hvT hvAux
      have hw := wEqZero_3 ψ.toRingHom (Finset.univ.map e)
        (fun i l => aeval x (pderiv l (subst c (ρ i)))) hx.2 (fun l => v (Sum.inr l))
        (fun l hl => hvT _ ((hinr l).2 hl)) fun i hi => by
          have := hvAux (Sum.inr i) fun hm => hi ((hinr i).1 hm)
          rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun l _ => by rw [hvT _ (hinl l), zero_mul]),
            zero_add] at this
          rw [← this]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [ρ', Sum.elim_inr]
          rw [renameEq_6, pderiv_rename Sum.inr_injective, aeval_rename]
          change _ = _ * aeval (fun l => x' (Sum.inr l)) _
          rw [hxr]
          rfl
      funext y
      rcases y with l | l
      · exact hvT _ (hinl l)
      · exact congrFun hw l
  obtain ⟨P₀, hP₀, hNeA, hvalAux⟩ := hE (G g) F L γ (ι ⊕ ι) c T ρ' h x' (by simp; omega) hLamBd4 hh hx'
  let σ : T → ι ⊕ Fin s := fun t => (Finset.mem_map.1 t.2).choose
  have hσ : ∀ t : T, E (σ t) = t := fun t => (Finset.mem_map.1 t.2).choose_spec.2
  let φ : Option T → ι ⊕ Option (Fin s) := fun o => o.elim (Sum.inr none) fun t => Sum.map id some (σ t)
  have hφ : Function.Injective φ := by
    rintro (_ | t) (_ | t') hφ
    · rfl
    · rcases onePoint_32 : σ t' with l | j <;> simp [φ, onePoint_32] at hφ
    · rcases onePoint_32 : σ t with l | j <;> simp [φ, onePoint_32] at hφ
    · have : σ t = σ t' := (Sum.map_injective.2 ⟨Function.injective_id, Option.some_injective _⟩) hφ
      have := congrArg E this
      rw [hσ, hσ] at this
      exact congrArg some (Subtype.ext this)
  refine ⟨rename (Sum.map id φ) P₀, boundedDegreeRename hP₀ _, ?_, ?_⟩
  · rw [renameEq_6]
    exact fun h0 => hNeA (rename_injective φ hφ (by rw [h0, map_zero]))
  · rw [renameEq_6, aeval_rename]
    apply hΦ
    rw [map_zero, comp_aeval_apply, ← hvalAux]
    refine congrArg (fun f => aeval f (subst c P₀)) (funext fun o => ?_)
    rcases o with _ | t
    · simp [φ, baseChangeToAffine, subst, h, x', mul_comm]
    · obtain ⟨y, hy⟩ : ∃ y, σ t = y := ⟨_, rfl⟩
      have ht : (t : ι ⊕ ι) = E y := by rw [← hy, hσ]
      simp only [Function.comp_apply, φ, hy, Option.elim]
      rw [ht]
      rcases y with l | j <;> simp [E, baseChangeToAffine, x']
end Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
end
end

/- P.M78229 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
open Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.V.BddDegA AbcStatement NumberField Height MvPolynomial Module
/-- 取值为 ∑ t ∈ P.support, |(P.coeff t : ℝ)|。 -/ private def l1Aux {σ : Type} (P : MvPolynomial σ ℤ) : ℝ := ∑ t ∈ P.support, |(P.coeff t : ℝ)|
/-- 证明 l1Aux P = ∑ t ∈ S, |(P.coeff t : ℝ)|。 -/ private theorem coeffEq_7 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (hS : P.support ⊆ S) : l1Aux P = ∑ t ∈ S, |(P.coeff t : ℝ)| := by
  refine Finset.sum_subset hS fun t _ ht => ?_
  rw [MvPolynomial.notMem_support_iff.mp ht]
  simp
/-- 证明 l1Aux (P + Q) ≤ l1Aux P + l1Aux Q。 -/ private theorem supportBound {σ : Type} [DecidableEq σ] (P Q : MvPolynomial σ ℤ) :
    l1Aux (P + Q) ≤ l1Aux P + l1Aux Q := by
  classical
  set S := P.support ∪ Q.support
  rw [coeffEq_7 (P + Q) (support_add), coeffEq_7 P Finset.subset_union_left,
    coeffEq_7 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [show (P + Q).coeff t = P.coeff t + Q.coeff t by simp, Int.cast_add]
  exact abs_add_le _ _
/-- 估计 l1Aux (∑ s ∈ S, f s) 的上界。 -/ private theorem supportBound_2 {σ α : Type} [DecidableEq σ] (S : Finset α) (f : α → MvPolynomial σ ℤ) :
    l1Aux (∑ s ∈ S, f s) ≤ ∑ s ∈ S, l1Aux (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [l1Aux]
  | insert s S hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs]
    exact (supportBound _ _).trans (by linarith)
/-- 分类得 l1Aux (monomial m c) = |(c : ℝ)|。 -/ private theorem monomialEqNatAbs {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : l1Aux (monomial m c) = |(c : ℝ)| := by
  classical
  by_cases hc : c = 0
  · simp [l1Aux, hc]
  · simp [l1Aux, support_monomial, hc, coeff_monomial]
/-- 证明 l1Aux (mvPolyAux_150 D b) ≤ l1Aux b。 -/ private theorem mvPolyBound_15 {σ : Type} (D : ℕ) (b : MvPolynomial σ ℤ) :
    l1Aux (mvPolyAux_150 D b) ≤ l1Aux b := by
  classical
  refine (supportBound_2 _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
  rw [rename_monomial, monomial_mul_monomial, mul_one, monomialEqNatAbs]
/-- 证明 logHeight y ≤ ∑ i, logHeight₁ (y i)。 -/ private theorem logHeightBound_7 {F ι : Type} [Field F] [NumberField F] [Fintype ι] (y : ι → F) :
    logHeight y ≤ ∑ i, logHeight₁ (y i) := by
  set e := Fintype.equivFin ι
  rw [← logHeight_comp_equiv e.symm y]
  refine (heightBound_2 (y ∘ e.symm)).trans (le_of_eq ?_)
  exact Equiv.sum_comp e.symm fun i => logHeight₁ (y i)
/-- 估计 logHeight₁ x 的上界。 -/ private theorem logHeightLeFinrank_5 {F ι : Type} [Field F] [NumberField F] [Fintype ι] {g : ℕ} (w : ι → F) {x : F}
    {p q : MvPolynomial ι ℤ} (hp : BddDegA g p) (hq : BddDegA g q) (hq0Aux : aeval w q ≠ 0)
    (hx : aeval w q * x = aeval w p) :
    logHeight₁ x ≤ finrank ℚ F * (g * Real.log 2) + g * ∑ l, logHeight₁ (w l) := by
  classical
  set h : Fin 2 → MvPolynomial (Option ι) ℤ := fun j => mvPolyAux_150 g (![p, q] j)
  have hb : ∀ j, BddDegA g (![p, q] j) := by
    intro j
    fin_cases j
    exacts [hp, hq]
  have hH : ∀ j, (map (Int.castRingHom F) (h j)).IsHomogeneous g := fun j =>
    (mvPolyIsHomog_4 fun s hs => (le_totalDegree hs).trans (hb j).1).map _
  have key := logHeight_eval_le hH (fun o : Option ι => o.elim 1 w)
  have hvalAux : (fun j => eval (fun o : Option ι => o.elim 1 w) (map (Int.castRingHom F) (h j))) =
      ![aeval w p, aeval w q] := by
    funext j
    rw [eval_map, evalEq_43]
    fin_cases j <;> simp [aeval_def]
  have hsum : ∀ j, ∑ s ∈ (h j).support, |((h j).coeff s : ℝ)| ≤ (2 : ℝ) ^ g := by
    intro j
    refine (mvPolyBound_15 g _).trans ?_
    have h2 : ((∑ t ∈ (![p, q] j).support, ((![p, q] j).coeff t).natAbs : ℕ) : ℝ) ≤ 2 ^ g := by
      exact_mod_cast (hb j).2
    refine le_of_eq_of_le ?_ h2
    unfold l1Aux
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    rfl
  have hB := maxLeFinrank (F := F) h (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hsum
  have hLogBound_43 : Real.log (max (mulHeightBound fun j => map (Int.castRingHom F) (h j)) 1) ≤
      finrank ℚ F * (g * Real.log 2) := by
    calc _ ≤ Real.log (((2 : ℝ) ^ g) ^ finrank ℚ F) := Real.log_le_log (by positivity) hB
      _ = _ := by rw [Real.log_pow, Real.log_pow]
  have hy : logHeight (fun o : Option ι => o.elim 1 w) ≤ ∑ l, logHeight₁ (w l) := by
    refine (logHeightBound_7 _).trans (le_of_eq ?_)
    rw [Fintype.sum_option]
    simp [logHeight₁_one]
  have hxq : x = aeval w p / aeval w q := by rw [eq_div_iff hq0Aux, mul_comm, hx]
  rw [hvalAux] at key
  rw [hxq, logHeight₁_div_eq_logHeight]
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  nlinarith [mul_le_mul_of_nonneg_left hy hg]
/-- 证明 b ≤ arithmeticAux a b。 -/ private theorem addBound_68 (a b : ℕ) : b ≤ arithmeticAux a b :=
  (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)
/-- 证明条件 ArithVariantsCond_15。 -/ theorem addBoundIdLeIterateOfIdLe : ArithVariantsCond_15 := by
  intro a G G' hs g F ι _ _ _ w x ⟨p, q, hp, hq, hq0Aux, hx⟩
  have hidAux : ∀ b, id b ≤ G b := fun b => (addBound_68 a b).trans (hs.1.2 b)
  have hDerivativeEq_2 : (g : ℝ) ≤ G' g := by
    exact_mod_cast (Function.id_le_iterate_of_id_le hidAux 9 g).trans (hs.2 g)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have key := logHeightLeFinrank_5 w hp hq hq0Aux hx
  have hsum : ∑ l, logHeight₁ (w l) = finrank ℚ F * ∑ l, ht (w l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold ht
    field_simp
  have hH : 0 ≤ ∑ l, ht (w l) := Finset.sum_nonneg fun l _ => by
    unfold ht
    exact div_nonneg (zero_le_logHeight₁ _) hd.le
  have hLog3 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : (finrank ℚ F : ℝ) * (g * Real.log 2) ≤ finrank ℚ F * g :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hg hLog3) hd.le
  have h2 : (g : ℝ) * ((1 + ∑ l, ht (w l)) * finrank ℚ F) ≤ G' g * ((1 + ∑ l, ht (w l)) * finrank ℚ F) :=
    mul_le_mul_of_nonneg_right hDerivativeEq_2 (by positivity)
  rw [hsum] at key
  rw [show ht x = logHeight₁ x / finrank ℚ F from rfl, div_le_iff₀ hd]
  nlinarith
end Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
end
end

/- P.M90092 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
open MvPolynomial
namespace NumFieldPolyCond_3
/-- 证明 p.natDegree ≤ b.natDegree。 -/ theorem natDegreeBound_13 {R K : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field K]
    (f : R →+* K) (hf : Function.Injective f) {ϑ : K} {p b : Polynomial R} (hp : Irreducible p)
    (hp0 : 0 < p.natDegree) (hEvalEqZero_6 : p.eval₂ f ϑ = 0) (hb : b ≠ 0) (hEvalEqZero_5 : b.eval₂ f ϑ = 0) :
    p.natDegree ≤ b.natDegree := by
  let : Algebra (FractionRing R) K := (IsFractionRing.lift hf).toAlgebra
  have hcomp : ∀ q : Polynomial R,
      Polynomial.aeval ϑ (q.map (algebraMap R (FractionRing R))) = q.eval₂ f ϑ := by
    intro q
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    congr 1
    ext r
    exact IsFractionRing.lift_algebraMap hf r
  have hinj : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective _ _
  have hirr : Irreducible (p.map (algebraMap R (FractionRing R))) :=
    ((hp.isPrimitive hp0.ne').irreducible_iff_irreducible_map_fraction_map).1 hp
  have hminAux := minpoly.eq_of_irreducible hirr (by rw [hcomp]; exact hEvalEqZero_6)
  have hb' : b.map (algebraMap R (FractionRing R)) ≠ 0 := by
    rwa [Ne, Polynomial.map_eq_zero_iff hinj]
  have hle := minpoly.degree_le_of_ne_zero (FractionRing R) ϑ hb' (by rw [hcomp]; exact hEvalEqZero_5)
  have hlc : (p.map (algebraMap R (FractionRing R))).leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hirr.ne_zero)
  rw [← hminAux, Polynomial.degree_mul_C hlc] at hle
  have := Polynomial.natDegree_le_natDegree hle
  rwa [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj] at this
/-- 选取 V 使 Irreducible V。 -/ theorem irreducibleEqZero_2 {A K : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [Field K] (φ : A →+* K) {W : A} (hW : W ≠ 0) (hφ : φ W = 0) :
    ∃ V, Irreducible V ∧ V ∣ W ∧ φ V = 0 := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hW
  have hu' : φ (UniqueFactorizationMonoid.factors W).prod = 0 := by
    rw [← hu, map_mul] at hφ
    exact (mul_eq_zero.1 hφ).resolve_right (u.isUnit.map φ).ne_zero
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hu'
  obtain ⟨V, hV, hV0⟩ := hu'
  exact ⟨V, UniqueFactorizationMonoid.irreducible_of_factor V hV,
    UniqueFactorizationMonoid.dvd_of_mem_factors hV, hV0⟩
/-- 证明含多项式取值的等式。 -/ theorem optionEquivLeftEqAeval_4 {s : ℕ} {F K : Type} [Field F] [Field K] [Algebra F K] (ϑ : K) (t : Fin s → K)
    (V : MvPolynomial (Option (Fin s)) F) :
    (optionEquivLeft F (Fin s) V).eval₂ (aeval t).toRingHom ϑ = aeval (fun o : Option (Fin s) => o.elim ϑ t) V := by
  have key : (Polynomial.eval₂RingHom (aeval t).toRingHom ϑ).comp
      (optionEquivLeft F (Fin s)).toRingEquiv.toRingHom = (aeval (fun o : Option (Fin s) => o.elim ϑ t)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option (Fin s)) F →+* K => g V) key
end NumFieldPolyCond_3
open NumFieldPolyCond_3 in
/-- 证明条件 NumFieldPolyCond_3。 -/ theorem aevalElim_4 : NumFieldPolyCond_3 := by
  intro s F K _ _ _ W ϑ t hW ht hEvalDerivationEqZero
  set φ := aeval (R := F) (fun o : Option (Fin s) => o.elim ϑ t) with hφ
  obtain ⟨V₀, hToRingHom, hDvdOfMulRightDvdEq, locInl⟩ := irreducibleEqZero_2 φ.toRingHom hW hEvalDerivationEqZero
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 hToRingHom.ne_zero
  set V := C (V₀.coeff α)⁻¹ * V₀ with hVdef
  have hunit : IsUnit (C (V₀.coeff α)⁻¹ : MvPolynomial (Option (Fin s)) F) :=
    (isUnit_iff_ne_zero.2 (inv_ne_zero hα)).map C
  have hirr : Irreducible V := (irreducible_isUnit_mul hunit).2 hToRingHom
  have hHpdeg : φ V = 0 := by
    rw [hVdef, map_mul]
    exact mul_eq_zero_of_right _ locInl
  have hinj : Function.Injective (aeval (R := F) t) := ht
  set p := optionEquivLeft F (Fin s) V with hp
  have hpdeg : p.natDegree = V.degreeOf none := natDegree_optionEquivLeft F V
  have hEvalEqZero_6 : p.eval₂ (aeval t).toRingHom ϑ = 0 := by rw [hp, optionEquivLeftEqAeval_4]; exact hHpdeg
  have hIrreducibleEqMulEquiv : Irreducible p := (MulEquiv.irreducible_iff (optionEquivLeft F (Fin s)).toMulEquiv).2 hirr
  have hpos : 0 < V.degreeOf none := by
    rw [← hpdeg, Nat.pos_iff_ne_zero]
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C] at hEvalEqZero_6
    have hc : p.coeff 0 = 0 := hinj (by simpa using hEvalEqZero_6)
    have : p = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    exact hIrreducibleEqMulEquiv.ne_zero this
  refine ⟨V, ?_, ⟨α, ?_⟩, hHpdeg, hpos, fun b hMinpolyEqBy hEvalEqZero_5 => ?_⟩
  · refine dvd_trans ⟨C (V₀.coeff α), ?_⟩ hDvdOfMulRightDvdEq
    rw [hVdef, mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hα, map_one, one_mul]
  · rw [hVdef, coeff_C_mul, inv_mul_cancel₀ hα]
  · by_contra hb
    have := natDegreeBound_13 (aeval t).toRingHom hinj hIrreducibleEqMulEquiv (hpdeg ▸ hpos) hEvalEqZero_6 hb hEvalEqZero_5
    omega
end Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
end
end

end
