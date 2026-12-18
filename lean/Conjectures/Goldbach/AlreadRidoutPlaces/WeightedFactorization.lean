import Mathlib
import Conjectures.Goldbach.AlreadRidoutPlaces.PrimeSpecialization

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 通过分解与单位条件限制二元式的可能因子。 -/

/- P.M17753 → P.AbcPolynomialMethod.WeightedBinaryForms.WfIH
   直接导入 P.M53251。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open MvPolynomial
variable {k : Type*} [Field k] {a b : ℕ}
/-- 分别计算两个指数分量对单项式权的贡献。 原名 w439130.v447140.w851393.w872596。-/
private theorem twoWeights (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (Arithmetic.Roth.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, Arithmetic.Roth.wt]
/-- 足够高次的齐次式属于两给定式生成的理想。 原名 w439130.v447140.w851393.w207807。-/
def HighDegreeSpan (a b : ℕ) (f g : MvPolynomial (Fin 2) k) (wf matrixInProof_104 : ℕ) : Prop :=
  ∀ (n : ℕ) (h : MvPolynomial (Fin 2) k), h.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) n →
    wf + matrixInProof_104 < n + a + b → h ∈ Ideal.span {f, g}
/-- 交换两个生成元保留高次包含性质。 原名 w439130.v447140.w851393.w207807.symm。-/
theorem HighDegreeSpan.symm {f g : MvPolynomial (Fin 2) k} {wf matrixInProof_104 : ℕ}
    (H : HighDegreeSpan a b f g wf matrixInProof_104) : HighDegreeSpan a b g f matrixInProof_104 wf := by
  intro n h hh hn
  have := H n h hh (by omega)
  rwa [Set.pair_comm] at this
/-- 一个生成元是单位时，生成的理想为全环。 原名 w439130.v447140.w851393.w167217。-/
theorem spanOfUnit {f g : MvPolynomial (Fin 2) k} {wf matrixInProof_104 : ℕ} (hu : IsUnit f) :
    HighDegreeSpan a b f g wf matrixInProof_104 := by
  intro n h _ _
  obtain ⟨u, rfl⟩ := hu
  exact Ideal.mem_span_pair.2 ⟨h * ↑u⁻¹, 0, by simp [mul_assoc]⟩
/-- 将生成元替换为包含它的理想的生成元。 原名 w439130.v447140.w851393.w207807.mono。-/
theorem HighDegreeSpan.mono {f g g' : MvPolynomial (Fin 2) k} {wf matrixInProof_104 : ℕ}
    (H : HighDegreeSpan a b f g' wf matrixInProof_104) (hg' : g' ∈ Ideal.span {f, g}) : HighDegreeSpan a b f g wf matrixInProof_104 := by
  intro n h hh hn
  refine (Ideal.span_le.2 ?_) (H n h hh hn)
  exact Set.insert_subset_iff.2 ⟨Ideal.subset_span (Set.mem_insert _ _), Set.singleton_subset_iff.2 hg'⟩
/-- 齐次式在本次数上的分量就是自身。 原名 w439130.v447140.w851393.w121514。-/
private theorem componentSelf {h : MvPolynomial (Fin 2) k} {n : ℕ}
    (hh : h.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) n) :
    weightedHomogeneousComponent (Arithmetic.Roth.wt a b) n h = h := by
  ext d
  rw [coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · rfl
  · by_contra hNeInProof
    exact hd (hh (Ne.symm hNeInProof))
/-- 齐次因子权高于指定次数时，乘积相应分量为零。 原名 w439130.v447140.w851393.w795643。-/
private theorem componentBelow {f A : MvPolynomial (Fin 2) k} {w n : ℕ}
    (hf : f.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w) (hn : n < w) :
    weightedHomogeneousComponent (Arithmetic.Roth.wt a b) n (A * f) = 0 := by
  ext d
  rw [coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · rw [coeff_mul]
    refine (Finset.sum_eq_zero fun x hx => ?_).trans (by simp)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h0 : f.coeff x.2 = 0
    · rw [h0, mul_zero]
    · exfalso
      have h1 := hf h0
      have h2 : Finsupp.weight (Arithmetic.Roth.wt a b) d =
          Finsupp.weight (Arithmetic.Roth.wt a b) x.1 + Finsupp.weight (Arithmetic.Roth.wt a b) x.2 := by
        rw [← hx, map_add]
      omega
  · rfl
/-- 取乘积分量时提出齐次因子，并扣除其权。 原名 w439130.v447140.w851393.w009679。-/
private theorem componentProduct {f A : MvPolynomial (Fin 2) k} {w n : ℕ}
    (hf : f.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w) (hn : w ≤ n) :
    weightedHomogeneousComponent (Arithmetic.Roth.wt a b) n (A * f) =
      weightedHomogeneousComponent (Arithmetic.Roth.wt a b) (n - w) A * f := by
  ext d
  rw [coeff_weightedHomogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [coeff_weightedHomogeneousComponent]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h0 : f.coeff x.2 = 0
    · rw [h0, mul_zero, mul_zero]
    · have h1 := hf h0
      have h2 : Finsupp.weight (Arithmetic.Roth.wt a b) d =
          Finsupp.weight (Arithmetic.Roth.wt a b) x.1 + Finsupp.weight (Arithmetic.Roth.wt a b) x.2 := by
        rw [← hx, map_add]
      rw [if_pos (by omega)]
  · symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [coeff_weightedHomogeneousComponent]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h0 : f.coeff x.2 = 0
    · rw [h0, mul_zero]
    · have h1 := hf h0
      have h2 : Finsupp.weight (Arithmetic.Roth.wt a b) d =
          Finsupp.weight (Arithmetic.Roth.wt a b) x.1 + Finsupp.weight (Arithmetic.Roth.wt a b) x.2 := by
        rw [← hx, map_add]
      rw [if_neg (by omega), zero_mul]
/-- 含齐次因子的理想也包含其任意倍式的齐次分量。 原名 w439130.v447140.w851393.w063937。-/
private theorem componentInIdeal {f A : MvPolynomial (Fin 2) k} {w n : ℕ} (I : Ideal (MvPolynomial (Fin 2) k))
    (hf : f.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w) (hfI : f ∈ I) :
    weightedHomogeneousComponent (Arithmetic.Roth.wt a b) n (A * f) ∈ I := by
  by_cases hn : w ≤ n
  · rw [componentProduct hf hn]
    exact I.mul_mem_left _ hfI
  · rw [componentBelow hf (by omega)]
    exact I.zero_mem
/-- 将两个高次包含条件合并为对生成元乘积的条件。 原名 w439130.v447140.w851393.w207807.v229617。-/
theorem HighDegreeSpan.mulRight {f g₁ g₂ : MvPolynomial (Fin 2) k} {wf w₁ w₂ : ℕ}
    (hf : f.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) wf)
    (hg₁ : g₁.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w₁)
    (H₁ : HighDegreeSpan a b f g₁ wf w₁) (H₂ : HighDegreeSpan a b f g₂ wf w₂) :
    HighDegreeSpan a b f (g₁ * g₂) wf (w₁ + w₂) := by
  intro n h hh hn
  obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.1 (H₁ n h hh (by omega))
  have hsplit : h = weightedHomogeneousComponent (Arithmetic.Roth.wt a b) n (A * f) +
      weightedHomogeneousComponent (Arithmetic.Roth.wt a b) n (B * g₁) := by
    rw [← map_add, hAB, componentSelf hh]
  rw [hsplit]
  refine add_mem (componentInIdeal _ hf (Ideal.subset_span (Set.mem_insert _ _))) ?_
  by_cases hle : w₁ ≤ n
  · rw [componentProduct hg₁ hle]
    obtain ⟨C, D, hCD⟩ := Ideal.mem_span_pair.1
      (H₂ (n - w₁) _ (weightedHomogeneousComponent_isWeightedHomogeneous _ _) (by omega))
    rw [← hCD]
    exact Ideal.mem_span_pair.2 ⟨C * g₁, D, by ring⟩
  · rw [componentBelow hg₁ (by omega)]
    exact Ideal.zero_mem _
/-- 第一变量整除多项式当且仅当其在每项中的指数均非零。 原名 w439130.v447140.w851393.w873280。-/
private theorem varDvdIffSupport {φ : MvPolynomial (Fin 2) k} : X 0 ∣ φ ↔ ∀ e ∈ φ.support, e 0 ≠ 0 := by
  have hs : ({X 0} : Set (MvPolynomial (Fin 2) k)) = X '' {0} := Set.image_singleton.symm
  rw [← Ideal.mem_span_singleton, hs, mem_ideal_span_X_image]
  simp
/-- 多项式变量不是单位。 原名 w439130.v447140.w851393.w809600。-/
private theorem varNotUnit : ¬ IsUnit (X 0 : MvPolynomial (Fin 2) k) := by
  intro hu
  have := varDvdIffSupport.1 (isUnit_iff_dvd_one.1 hu) 0
    (by simp)
  simp at this
/-- 齐次式减去在第二坐标轴上的纯幂项后含第一变量因子。 原名 w439130.v447140.w851393.w614299。-/
private theorem axisRemainder (hb : 0 < b) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) n) :
    X 0 ∣ φ - monomial (Finsupp.single (1 : Fin 2) (n / b)) (φ.coeff (Finsupp.single (1 : Fin 2) (n / b))) := by
  rw [varDvdIffSupport]
  intro e he h0
  rw [mem_support_iff, coeff_sub, coeff_monomial] at he
  have he1 : e = Finsupp.single (1 : Fin 2) (e 1) := by
    ext i
    fin_cases i <;> simp [h0]
  by_cases hed : Finsupp.single (1 : Fin 2) (n / b) = e
  · rw [if_pos hed, hed, sub_self] at he
    exact he rfl
  · rw [if_neg hed, sub_zero] at he
    have hw := hφ he
    rw [twoWeights, h0, zero_mul, zero_add] at hw
    have h1 : e 1 = n / b := by rw [← hw, Nat.mul_div_cancel _ hb]
    apply hed
    rw [he1, h1]
/-- 第一变量不整除时，第二变量的纯幂项系数非零。 原名 w439130.v447140.w851393.w494043。-/
private theorem axisCoeffNonzero (hb : 0 < b) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) n) (h : ¬ X 0 ∣ φ) :
    φ.coeff (Finsupp.single (1 : Fin 2) (n / b)) ≠ 0 := by
  intro h0
  apply h
  have := axisRemainder hb hφ
  rwa [h0, monomial_zero, sub_zero] at this
/-- 纯幂项系数非零蕴含权整除次数。 原名 w439130.v447140.w851393.w930721。-/
private theorem axisDegree {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) n) (hc : φ.coeff (Finsupp.single (1 : Fin 2) (n / b)) ≠ 0) :
    n / b * b = n := by
  have := hφ hc
  rw [twoWeights] at this
  simpa using this
/-- 第一变量按第一项权齐次。 原名 w439130.v447140.w851393.w685462。-/
private theorem firstVarWeight :
    (X 0 : MvPolynomial (Fin 2) k).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) a :=
  isWeightedHomogeneous_monomial _ _ _ (by rw [twoWeights]; simp)
/-- 提出第一变量因子后，剩余式的次数降低其权。 原名 w439130.v447140.w851393.w193589。-/
private theorem removeVariable {g₁ : MvPolynomial (Fin 2) k} {w : ℕ}
    (h : (X 0 * g₁).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w) :
    g₁.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (w - a) ∧ (g₁ ≠ 0 → a ≤ w) := by
  have key : ∀ d, g₁.coeff d ≠ 0 → Finsupp.weight (Arithmetic.Roth.wt a b) d + a = w := by
    intro d hd
    have hNeInProof : (X 0 * g₁).coeff (d + Finsupp.single (0 : Fin 2) 1) ≠ (0 : k) := by rwa [mul_comm, coeff_mul_X]
    have hw := h hNeInProof
    rw [map_add, twoWeights (d := Finsupp.single (0 : Fin 2) 1)] at hw
    simpa using hw
  refine ⟨?_, fun hNeInProof => ?_⟩
  · intro d hd
    have := key d hd
    omega
  · obtain ⟨d, hd⟩ := ne_zero_iff.1 hNeInProof
    have := key d hd
    omega
/-- 同次齐次式之差仍为同次齐次式。 原名 w439130.v447140.w851393.w069832。-/
private theorem differenceWeight {φ ψ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h₁ : φ.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) n) (h₂ : ψ.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) n) :
    (φ - ψ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) n := by
  intro d hd
  rw [coeff_sub] at hd
  by_cases h : φ.coeff d = 0
  · rw [h, zero_sub, neg_ne_zero] at hd
    exact h₂ hd
  · exact h₁ h
/-- 用纯幂项证明齐次式与第一变量生成的理想覆盖高次分量。 原名 w439130.v447140.w851393.w672090。-/
theorem spanWithVariable (hb : 0 < b) {f : MvPolynomial (Fin 2) k} {wf : ℕ}
    (hf : f.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) wf) (hFDivisibility : ¬ X 0 ∣ f) :
    HighDegreeSpan a b f (X 0) wf a := by
  intro n h hh hn
  obtain ⟨q, hq⟩ := axisRemainder hb hh
  obtain ⟨r, hr⟩ := axisRemainder hb hf
  have hc := axisCoeffNonzero hb hf hFDivisibility
  have hmf := axisDegree hf hc
  have hmem : monomial (Finsupp.single (1 : Fin 2) (n / b)) (h.coeff (Finsupp.single (1 : Fin 2) (n / b))) ∈
      Ideal.span {f, X 0} := by
    by_cases h0 : h.coeff (Finsupp.single (1 : Fin 2) (n / b)) = 0
    · rw [h0, monomial_zero]
      exact Ideal.zero_mem _
    · have hnb := axisDegree hh h0
      have hle : wf / b ≤ n / b := by
        by_contra hlt
        push_neg at hlt
        have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul, hnb, hmf] at this
        omega
      have hM : monomial (Finsupp.single (1 : Fin 2) (wf / b)) (f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) = f - X 0 * r := by
        rw [← hr]
        ring
      have hsplit : monomial (Finsupp.single (1 : Fin 2) (n / b)) (h.coeff (Finsupp.single (1 : Fin 2) (n / b))) =
          monomial (Finsupp.single (1 : Fin 2) (n / b - wf / b))
              (h.coeff (Finsupp.single (1 : Fin 2) (n / b)) / f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) *
            monomial (Finsupp.single (1 : Fin 2) (wf / b)) (f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) := by
        rw [monomial_mul, ← Finsupp.single_add, Nat.sub_add_cancel hle, div_mul_cancel₀ _ hc]
      have key : monomial (Finsupp.single (1 : Fin 2) (n / b - wf / b))
            (h.coeff (Finsupp.single (1 : Fin 2) (n / b)) / f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) * f +
          -(monomial (Finsupp.single (1 : Fin 2) (n / b - wf / b))
            (h.coeff (Finsupp.single (1 : Fin 2) (n / b)) / f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) * r) * X 0 ∈
          Ideal.span {f, X 0} := Ideal.mem_span_pair.2 ⟨_, _, rfl⟩
      convert key using 1
      rw [hsplit, hM]
      ring
  rw [sub_eq_iff_eq_add.1 hq]
  refine add_mem ?_ hmem
  rw [mul_comm]
  exact Ideal.mul_mem_left _ q (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
/-- 从第二生成元提出变量因子，降次应用归纳假设。 原名 w439130.v447140.w851393.w881865。-/
theorem spanFactorStep (hb : 0 < b) {f g g₁ : MvPolynomial (Fin 2) k} {wf matrixInProof_104 : ℕ}
    (hf : f.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) wf) (hg : g.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) matrixInProof_104)
    (hfg : IsRelPrime f g) (hFDivisibility : ¬ X 0 ∣ f) (hg₁ : g = X 0 * g₁)
    (IH : a ≤ matrixInProof_104 → ∀ g₂ : MvPolynomial (Fin 2) k, g₂.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (matrixInProof_104 - a) →
      IsRelPrime f g₂ → HighDegreeSpan a b f g₂ wf (matrixInProof_104 - a)) :
    HighDegreeSpan a b f g wf matrixInProof_104 := by
  subst hg₁
  obtain ⟨h₁, h₂⟩ := removeVariable hg
  by_cases h0 : g₁ = 0
  · subst h0
    exact spanOfUnit (hfg dvd_rfl (by rw [mul_zero]; exact dvd_zero f))
  have hle := h₂ h0
  have H := HighDegreeSpan.mulRight hf firstVarWeight (spanWithVariable hb hf hFDivisibility)
    (IH hle g₁ h₁ fun d hd₁ hd₂ => hfg hd₁ (dvd_mul_of_dvd_right hd₂ _))
  rwa [Nat.add_sub_cancel' hle] at H
/-- 两式均无变量因子时，消去轴上纯幂项后降次。 原名 w439130.v447140.w851393.w472968。-/
theorem spanCancelStep (hb : 0 < b) {f g : MvPolynomial (Fin 2) k} {wf matrixInProof_104 : ℕ}
    (hf : f.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) wf) (hg : g.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) matrixInProof_104)
    (hfg : IsRelPrime f g) (hFDivisibility : ¬ X 0 ∣ f) (hGDivisibility : ¬ X 0 ∣ g) (hle : wf ≤ matrixInProof_104)
    (IH : a ≤ matrixInProof_104 → ∀ g₂ : MvPolynomial (Fin 2) k, g₂.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (matrixInProof_104 - a) →
      IsRelPrime f g₂ → HighDegreeSpan a b f g₂ wf (matrixInProof_104 - a)) :
    HighDegreeSpan a b f g wf matrixInProof_104 := by
  have hc := axisCoeffNonzero hb hf hFDivisibility
  have he := axisCoeffNonzero hb hg hGDivisibility
  have hmf := axisDegree hf hc
  have hng := axisDegree hg he
  have hmn : wf / b ≤ matrixInProof_104 / b := Nat.div_le_div_right hle
  obtain ⟨t, ht⟩ : ∃ t : MvPolynomial (Fin 2) k, t = monomial (Finsupp.single (1 : Fin 2) (matrixInProof_104 / b - wf / b))
      (g.coeff (Finsupp.single (1 : Fin 2) (matrixInProof_104 / b)) / f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) := ⟨_, rfl⟩
  have htwImpl : t.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (matrixInProof_104 - wf) := by
    have hw : (matrixInProof_104 / b - wf / b) * b = matrixInProof_104 - wf := by rw [Nat.sub_mul, hng, hmf]
    rw [ht]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [twoWeights]; simpa using hw)
  have htf : (t * f).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) matrixInProof_104 := by
    have := htwImpl.mul hf
    rwa [Nat.sub_add_cancel hle] at this
  obtain ⟨g', hg'⟩ : ∃ g' : MvPolynomial (Fin 2) k, g' = g - t * f := ⟨_, rfl⟩
  have hAevalIdentity_117 : g'.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) matrixInProof_104 := hg' ▸ differenceWeight hg htf
  have hcoefImpl : g'.coeff (Finsupp.single (1 : Fin 2) (matrixInProof_104 / b)) = 0 := by
    have hs : Finsupp.single (1 : Fin 2) (matrixInProof_104 / b) =
        Finsupp.single (1 : Fin 2) (matrixInProof_104 / b - wf / b) + Finsupp.single (1 : Fin 2) (wf / b) := by
      rw [← Finsupp.single_add, Nat.sub_add_cancel hmn]
    have key : (t * f).coeff (Finsupp.single (1 : Fin 2) (matrixInProof_104 / b)) = g.coeff (Finsupp.single (1 : Fin 2) (matrixInProof_104 / b)) := by
      rw [ht, hs, coeff_monomial_mul, ← hs, div_mul_cancel₀ _ hc]
    rw [hg', coeff_sub, key, sub_self]
  have hgt : g = g' + t * f := by rw [hg']; ring
  by_cases hg0 : g' = 0
  · exact spanOfUnit (hfg dvd_rfl ⟨t, by rw [hgt, hg0, zero_add, mul_comm]⟩)
  obtain ⟨q, hq⟩ : X 0 ∣ g' := by
    have := axisRemainder hb hAevalIdentity_117
    rwa [hcoefImpl, monomial_zero, sub_zero] at this
  have hrel : IsRelPrime f g' := fun d hd₁ hd₂ =>
    hfg hd₁ (by rw [hgt]; exact dvd_add hd₂ (dvd_mul_of_dvd_right hd₁ t))
  refine (spanFactorStep hb hf hAevalIdentity_117 hrel hFDivisibility hq IH).mono ?_
  rw [hg']
  exact Ideal.mem_span_pair.2 ⟨-t, 1, by ring⟩
/-- 对次数归纳，证明互素的齐次式生成所有足够高的齐次分量。 原名 w439130.v447140.w851393.w344273。-/
theorem coprimeSpanInduction (ha : 0 < a) (hb : 0 < b) :
    ∀ (N : ℕ) (f g : MvPolynomial (Fin 2) k) (wf matrixInProof_104 : ℕ), wf + matrixInProof_104 = N →
      f.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) wf → g.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) matrixInProof_104 →
      IsRelPrime f g → HighDegreeSpan a b f g wf matrixInProof_104 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro f g wf matrixInProof_104 hN hf hg hfg
  have IH' : ∀ (f' g' : MvPolynomial (Fin 2) k) (wf' hIHMvPolynomial : ℕ), wf' + hIHMvPolynomial < N →
      f'.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) wf' → g'.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) hIHMvPolynomial →
      IsRelPrime f' g' → HighDegreeSpan a b f' g' wf' hIHMvPolynomial :=
    fun f' g' wf' hIHMvPolynomial hlt => IH _ hlt f' g' wf' hIHMvPolynomial rfl
  by_cases hFDivisibility : X 0 ∣ f
  · obtain ⟨f₁, hf₁⟩ := hFDivisibility
    have hGDivisibility : ¬ X 0 ∣ g := fun hd => varNotUnit (hfg ⟨f₁, hf₁⟩ hd)
    exact (spanFactorStep hb hg hf hfg.symm hGDivisibility hf₁
      fun _ g₂ h₁ h₂ => IH' _ _ _ _ (by omega) hg h₁ h₂).symm
  by_cases hGDivisibility : X 0 ∣ g
  · obtain ⟨g₁, hg₁⟩ := hGDivisibility
    exact spanFactorStep hb hf hg hfg hFDivisibility hg₁
      fun _ g₂ h₁ h₂ => IH' _ _ _ _ (by omega) hf h₁ h₂
  rcases le_total wf matrixInProof_104 with hle | hle
  · exact spanCancelStep hb hf hg hfg hFDivisibility hGDivisibility hle
      fun _ g₂ h₁ h₂ => IH' _ _ _ _ (by omega) hf h₁ h₂
  · exact (spanCancelStep hb hg hf hfg.symm hGDivisibility hFDivisibility hle
      fun _ g₂ h₁ h₂ => IH' _ _ _ _ (by omega) hg h₁ h₂).symm
/-- 将高次包含性质应用于单个变量的幂。 原名 w439130.v447140.w851393.w889138。-/
theorem eliminateVariablePower : CoprimeElimination := by
  intro p _ a b wf matrixInProof_104 K f g i ha hb _ hf hg hfg hK
  have hX : (X i ^ K : BinaryRing p).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (Arithmetic.Roth.wt a b i * K) := by
    rw [X_pow_eq_monomial]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [twoWeights]; fin_cases i <;> simp [Arithmetic.Roth.wt, mul_comm])
  obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.1
    (coprimeSpanInduction ha hb _ f g wf matrixInProof_104 rfl hf hg hfg _ _ hX hK)
  exact ⟨A, B, hAB.symm⟩
end Arithmetic.Roth.WittDerivationOperator
end
end

/- P.M25564 → P.AbcPolynomialMethod.WeightedBinaryForms.HaveIDecompositionMonoid
   直接导入 P.M53251。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
/-- 从幂整除乘积的条件中消去互素因子。 原名 w439130.v447140.w851393.w383796。-/
theorem cancelCoprimePower {R : Type*} [CommRing R] [DecompositionMonoid R] {x h y : R} (m : ℕ)
    (hx : IsRelPrime x h) (hd : h ^ m ∣ x * y) : h ^ m ∣ y := by
  have hp : IsRelPrime (h ^ m) x := by
    first
      | exact hx.symm.pow_left
      | exact IsRelPrime.pow_left hx.symm
      | (induction m with
          | zero => simpa using isRelPrime_one_left
          | succ n ih => rw [pow_succ]; exact ih.mul_left hx.symm)
  first
    | exact hp.dvd_of_dvd_mul_left hd
    | exact hp.dvd_of_dvd_mul_right hd
    | exact hp.dvd_of_dvd_mul_left (by rwa [mul_comm] at hd)
    | exact hp.dvd_of_dvd_mul_right (by rwa [mul_comm] at hd)
/-- 逐项消去与底数互素的有限乘积。 原名 w439130.v447140.w851393.w876781。-/
theorem cancelCoprimeProduct {R ι : Type*} [CommRing R] [DecompositionMonoid R] {h y : R}
    (m : ℕ) (x : ι → R) (t : Finset ι) (hx : ∀ k ∈ t, IsRelPrime (x k) h)
    (hd : h ^ m ∣ (∏ k ∈ t, x k) * y) : h ^ m ∣ y := by
  classical
  revert hx hd
  refine Finset.induction_on t ?_ ?_
  · intro _ hd
    simpa using hd
  · intro a t ha ih hx hd
    rw [Finset.prod_insert ha, mul_assoc] at hd
    exact ih (fun k hk => hx k (Finset.mem_insert_of_mem hk))
      (cancelCoprimePower m (hx a (Finset.mem_insert_self a t)) hd)
/-- 一次式斜率非零时，可将展开截断到和式的次数上界。 原名 w439130.v447140.w851393.w209513。-/
theorem truncateExpansion {R : Type*} [CommRing R] [IsDomain R] (u v : R) (hu : u ≠ 0)
    (c : ℕ → R) (n T : ℕ)
    (hdegImpl : (∑ j ∈ Finset.range (n + 1),
      Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j).natDegree ≤ T) :
    ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j =
      ∑ j ∈ Finset.range (T + 1),
        Polynomial.C (if j ≤ n then c j else 0) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j := by
  classical
  set om : Polynomial R := Polynomial.C u * Polynomial.X + Polynomial.C v with hom
  have hMinpolyIdentity_2 : om.natDegree ≤ 1 := by
    first
      | exact Polynomial.natDegree_linear_le
      | (rw [hom]; compute_degree)
  have hCoeffIdentity_50 : om.coeff 1 = u := by simp [hom]
  have hlowImpl : ∀ j l : ℕ, j < l → (om ^ j).coeff l = 0 := by
    intro j l hjl
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have h1 : (om ^ j).natDegree ≤ j * om.natDegree := Polynomial.natDegree_pow_le
    have h2 : j * om.natDegree ≤ j := by simpa using Nat.mul_le_mul_left j hMinpolyIdentity_2
    omega
  have hdiag : ∀ j : ℕ, (om ^ j).coeff j = u ^ j := by
    intro j
    have := Polynomial.coeff_pow_of_natDegree_le (m := j) hMinpolyIdentity_2
    simpa [hCoeffIdentity_50] using this
  have hzeroImpl : ∀ j, T < j → j ≤ n → c j = 0 := by
    by_contra hNeInProof
    push_neg at hNeInProof
    let S := (Finset.range (n + 1)).filter (fun j => T < j ∧ c j ≠ 0)
    have hS : S.Nonempty := by
      obtain ⟨j, h1, h2, h3⟩ := hNeInProof
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h1, h3⟩⟩
    have hJImpl := Finset.mem_filter.1 (S.max'_mem hS)
    have hmax : ∀ j ∈ S, j ≤ S.max' hS := fun j hj => S.le_max' j hj
    have hc0 : (∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * om ^ j).coeff (S.max' hS) =
        c (S.max' hS) * u ^ (S.max' hS) := by
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (S.max' hS)]
      · rw [Polynomial.coeff_C_mul, hdiag]
      · intro j hj hjJImpl
        rw [Polynomial.coeff_C_mul]
        rcases lt_or_gt_of_ne hjJImpl with hlt | hgt
        · rw [hlowImpl j _ hlt, mul_zero]
        · have hcj : c j = 0 := by
            by_contra hcj
            have hjSImpl : j ∈ S := Finset.mem_filter.2 ⟨hj, by omega, hcj⟩
            have := hmax j hjSImpl
            omega
          rw [hcj, zero_mul]
      · intro hJn
        exact absurd hJImpl.1 hJn
    have hc1 : (∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * om ^ j).coeff (S.max' hS) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegImpl hJImpl.2.1)
    rw [hc0] at hc1
    exact mul_ne_zero hJImpl.2.2 (pow_ne_zero _ hu) hc1
  have e1 : ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * om ^ j =
      ∑ j ∈ Finset.range (n + 1), Polynomial.C (if j ≤ n then c j else 0) * om ^ j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    simp [this]
  have e2 : ∀ N, n ≤ N → ∑ j ∈ Finset.range (n + 1), Polynomial.C (if j ≤ n then c j else 0) * om ^ j =
      ∑ j ∈ Finset.range (N + 1), Polynomial.C (if j ≤ n then c j else 0) * om ^ j := by
    intro N hN
    refine Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega) ?_
    intro j _ hj'
    simp only [Finset.mem_range] at hj'
    have : ¬ j ≤ n := by omega
    simp [this]
  have e3Impl : ∀ N, T ≤ N → ∑ j ∈ Finset.range (T + 1), Polynomial.C (if j ≤ n then c j else 0) * om ^ j =
      ∑ j ∈ Finset.range (N + 1), Polynomial.C (if j ≤ n then c j else 0) * om ^ j := by
    intro N hN
    refine Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega) ?_
    intro j _ hj'
    simp only [Finset.mem_range] at hj'
    by_cases hjn : j ≤ n
    · simp [hjn, hzeroImpl j (by omega) hjn]
    · simp [hjn]
  rw [e1, e2 (max n T) (le_max_left _ _), e3Impl (max n T) (le_max_right _ _)]
set_option maxHeartbeats 600000 in
/-- 将逐行整除条件合并为行列式的因子幂下界。 原名 w439130.v447140.w851393.w284035。-/
theorem jetDivisibility (primeCondition_29 : OrderDerivative) (isWeightedHomogeneous_35 : DerivationRules) : JetDivisible := by
  classical
  intro p _ a b T r m h om Q hom hQ hind hm
  haveI : DecompositionMonoid (BinaryRing p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (BinaryRing p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (BinaryRing p); exact inferInstance)
  obtain ⟨u, v, g, w, rfl, -, hu, -⟩ := id hom
  by_cases hu0 : u = 0
  · have hh : IsUnit h := hu (hu0 ▸ dvd_zero h) dvd_rfl
    exact (hh.pow m).dvd
  have mulLeAdd : ∀ k : ℕ, OrderAtLeast p a b h (Polynomial.C u * Polynomial.X + Polynomial.C v) (r - k) ((twistedDeriv p b)^[k] Q) ∧
      ((twistedDeriv p b)^[k] Q).natDegree ≤ T := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using hind, by simpa using hQ⟩
    | succ k ih =>
      rw [show (twistedDeriv p b)^[k + 1] Q = twistedDeriv p b ((twistedDeriv p b)^[k] Q) from Function.iterate_succ_apply' _ _ _,
        show r - (k + 1) = r - k - 1 by omega]
      exact ⟨primeCondition_29 p a b (r - k) h _ _ hom ih.1, ((isWeightedHomogeneous_35 p a b 0 ((twistedDeriv p b)^[k] Q) 0).2.1).trans ih.2⟩
  have hrep : ∀ k : Fin (T + 1), ∃ (s : BinaryRing p) (c : ℕ → BinaryRing p), IsRelPrime s h ∧
      (∀ j, h ^ (r - (k : ℕ) - p * j) ∣ c j) ∧
      Polynomial.C s * (twistedDeriv p b)^[(k : ℕ)] Q = ∑ j ∈ Finset.range (T + 1),
        Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j := by
    intro k
    obtain ⟨hI, hd⟩ := mulLeAdd k
    obtain ⟨s, w', n, c, -, hs, hc, heq⟩ := hI
    refine ⟨s, fun j => if j ≤ n then c j else 0, hs, fun j => ?_, ?_⟩
    · by_cases hjn : j ≤ n
      · simpa [hjn] using hc j
      · simp [hjn]
    · rw [heq]
      exact truncateExpansion u v hu0 c n T
        (by rw [← heq]; exact (Polynomial.natDegree_C_mul_le _ _).trans hd)
  choose s c hs hc heq using hrep
  have hmat : Matrix.diagonal s * jetMatrix p b T Q =
      (Matrix.of fun k j : Fin (T + 1) => c k j) *
        (Matrix.of fun j l : Fin (T + 1) =>
          ((Polynomial.C u * Polynomial.X + Polynomial.C v) ^ (j : ℕ)).coeff l) := by
    refine Matrix.ext fun k l => ?_
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [jetMatrix, Matrix.of_apply]
    rw [← Polynomial.coeff_C_mul, heq k, Polynomial.finsetSum_coeff]
    have hF := Fin.sum_univ_eq_sum_range
      (fun j => (Polynomial.C (c k j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j).coeff (l : ℕ)) (T + 1)
    try simp only at hF
    rw [← hF]
    simp only [Polynomial.coeff_C_mul]
  have hdetImpl : (∏ k, s k) * (jetMatrix p b T Q).det =
      (Matrix.of fun k j : Fin (T + 1) => c k j).det *
        (Matrix.of fun j l : Fin (T + 1) =>
          ((Polynomial.C u * Polynomial.X + Polynomial.C v) ^ (j : ℕ)).coeff l).det := by
    rw [← Matrix.det_diagonal, ← Matrix.det_mul, hmat, Matrix.det_mul]
  have hSumEqAdd_3 : ∑ i : Fin (T + 1), (i : ℕ) = T * (T + 1) / 2 := by
    have hF := Fin.sum_univ_eq_sum_range (fun i => i) (T + 1)
    try simp only at hF
    rw [hF, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]
  have hSumEqRange : ∑ i : Fin (T + 1), (r - p * (i : ℕ)) = ∑ j ∈ Finset.range (T + 1), (r - p * j) := by
    have hF := Fin.sum_univ_eq_sum_range (fun j => r - p * j) (T + 1)
    try simp only at hF
    exact hF
  have hle : ∀ σ : Equiv.Perm (Fin (T + 1)), m ≤ ∑ i, (r - ((σ i : Fin (T + 1)) : ℕ) - p * (i : ℕ)) := by
    intro σ
    have e1 : ∑ i : Fin (T + 1), ((σ i : Fin (T + 1)) : ℕ) = ∑ i : Fin (T + 1), (i : ℕ) :=
      Equiv.sum_comp σ (fun i => (i : ℕ))
    have e4 : ∑ i : Fin (T + 1), (r - p * (i : ℕ)) ≤
        ∑ i, (r - ((σ i : Fin (T + 1)) : ℕ) - p * (i : ℕ)) + ∑ i : Fin (T + 1), ((σ i : Fin (T + 1)) : ℕ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      generalize p * (i : ℕ) = q
      omega
    generalize T * (T + 1) / 2 = K at hm hSumEqAdd_3
    omega
  have hC : h ^ m ∣ (Matrix.of fun k j : Fin (T + 1) => c k j).det := by
    rw [Matrix.det_apply']
    refine Finset.dvd_sum fun σ _ => ?_
    refine Dvd.dvd.mul_left ?_ _
    refine (pow_dvd_pow h (hle σ)).trans ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => by simpa using hc (σ i) i
  have h1 : h ^ m ∣ (∏ k, s k) * (jetMatrix p b T Q).det := by
    rw [hdetImpl]
    exact hC.mul_right _
  exact cancelCoprimeProduct m s Finset.univ (fun k _ => hs k) h1
end Arithmetic.Roth.WittDerivationOperator
end
end

/- P.M25969 → P.AbcPolynomialMethod.WeightedBinaryForms.IsUnitIntermediateField
   直接导入 P.M53251。-/
section
namespace Arithmetic.Roth.WittDerivationOperator
/-- 齐次式乘方时，加权次数乘以指数。 原名 w439130.v447140.w851393.w894871。-/
private theorem homogeneousPower {σ R : Type} [CommSemiring R] {w : σ → ℕ}
    {φ : MvPolynomial σ R} {m : ℕ} (h : φ.IsWeightedHomogeneous w m) (n : ℕ) :
    (φ ^ n).IsWeightedHomogeneous w (n * m) := by
  induction n with
  | zero => simpa using MvPolynomial.isWeightedHomogeneous_one (σ := σ) (R := R) w
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h
/-- 核对一次式展开中第 j 项各来源的加权次数一致。 原名 w439130.v447140.w851393.w861735。-/
private theorem shiftedDegreeBalance (E T w P j k : ℕ) (hjk : j ≤ k) (hkT : k ≤ T) (hE : P * k ≤ E) :
    E + T * w - j * (w + P) = E - P * k + (T - k) * w + (k - j) * (w + P) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, T = j + d + e := ⟨T - (j + d), by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f, E = P * (j + d) + f := ⟨E - P * (j + d), (Nat.add_sub_cancel' hE).symm⟩
  simp only [Nat.add_sub_cancel_left]
  apply Nat.sub_eq_of_eq_add
  ring
/-- 证明移位并清除分母后各系数满足指定齐次条件。 原名 w439130.v447140.w851393.w500297。-/
theorem shiftedWeights : ShiftedCoeffWeights := by
  intro p _ a b E T isUnitInProof u v Q hQ
  obtain ⟨intermediateFieldInProof_8, elimInProof_170⟩ : ∃ intermediateFieldInProof_8 : AuxPoly p, intermediateFieldInProof_8 = ∑ k ∈ Finset.range (T + 1),
      Polynomial.C (Q.coeff k * u ^ (T - k)) * (Polynomial.X + Polynomial.C (-v)) ^ k := ⟨_, rfl⟩
  have hdegImpl : intermediateFieldInProof_8.natDegree < T + 1 := by
    rw [elimInProof_170]
    refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_)
    have hk' : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
    rw [Polynomial.natDegree_X_add_C, mul_one]
    exact hk'
  refine ⟨intermediateFieldInProof_8.coeff, ?_, ?_⟩
  · have hcomp : Polynomial.eval₂ Polynomial.C (Polynomial.C u * Polynomial.X + Polynomial.C v) intermediateFieldInProof_8 =
        ∑ j ∈ Finset.range (T + 1), Polynomial.C (intermediateFieldInProof_8.coeff j) *
          (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j :=
      Polynomial.eval₂_eq_sum_range' _ hdegImpl _
    rw [← hcomp, elimInProof_170]
    simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
      Polynomial.eval₂_add, Polynomial.eval₂_X]
    conv_lhs => rw [Q.as_sum_range' (T + 1) (Nat.lt_succ_of_le hQ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_neg, add_neg_cancel_right, mul_pow,
      ← pow_sub_mul_pow u hk']
    simp only [map_mul, map_pow]
    ring
  · intro hIso hu hvAux j
    have submoduleZMod_125 : (-v).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (isUnitInProof + p * (a + b)) :=
      (MvPolynomial.mem_weightedHomogeneousSubmodule (PrimeClosure p) _ _ _).1
        (neg_mem ((MvPolynomial.mem_weightedHomogeneousSubmodule (PrimeClosure p) _ _ _).2 hvAux))
    rw [← MvPolynomial.mem_weightedHomogeneousSubmodule, elimInProof_170, Polynomial.finsetSum_coeff]
    refine Submodule.sum_mem _ fun k hk => ?_
    have hkT : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
    by_cases hjk : j ≤ k
    · by_cases hE : E < p * (a + b) * k
      · rw [(hIso k).2 hE, zero_mul, zero_mul]
        exact Submodule.zero_mem _
      · rw [MvPolynomial.mem_weightedHomogeneousSubmodule,
          shiftedDegreeBalance E T isUnitInProof (p * (a + b)) j k hjk hkT (Nat.le_of_not_lt hE)]
        have h3 : ((-v) ^ (k - j) * ((k.choose j : ℕ) : BinaryRing p)).IsWeightedHomogeneous (Arithmetic.Roth.wt a b)
            ((k - j) * (isUnitInProof + p * (a + b))) := by
          have hm := nsmul_mem ((MvPolynomial.mem_weightedHomogeneousSubmodule (PrimeClosure p) _ _ _).2
            (homogeneousPower submoduleZMod_125 (k - j))) (k.choose j)
          rw [MvPolynomial.mem_weightedHomogeneousSubmodule, nsmul_eq_mul,
            mul_comm ((k.choose j : ℕ) : BinaryRing p) _] at hm
          exact hm
        exact (((hIso k).1).mul (homogeneousPower hu (T - k))).mul h3
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, mul_zero]
      exact Submodule.zero_mem _
end Arithmetic.Roth.WittDerivationOperator
end

/- P.M32171 → P.AbcPolynomialMethod.WeightedBinaryForms.HaveIDecompositionMonoid2
   直接导入 P.M53251。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open APF APF.PPM.WCP MvPolynomial
/-- 偏导后原来的因子幂至多损失一阶。 原名 w439130.v447140.w851393.w885106。-/
theorem partialPowerDvd {R : Type*} [CommRing R] {h x : MvPolynomial (Fin 2) R} (m : ℕ)
    (hx : h ^ (m + 1) ∣ x) : h ^ m ∣ pderiv 0 x := by
  obtain ⟨e, rfl⟩ := hx
  have : pderiv 0 (h ^ (m + 1) * e) = h ^ m * (h * pderiv 0 e + ((m : MvPolynomial (Fin 2) R) + 1) * pderiv 0 h * e) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring
  rw [this]
  exact dvd_mul_right _ _
set_option maxHeartbeats 600000 in
/-- 对一次式展开逐项求导，证明阶的下界至多降低一。 原名 w439130.v447140.w851393.w779845。-/
theorem derivativeOrder (isWeightedHomogeneous_35 : DerivationRules) : OrderDerivative := by
  intro p _ a b r h om Q hG hI
  obtain ⟨s, w, n, c, hs, hsh, hc, hQ⟩ := hI
  obtain ⟨u, v, g, w', -, -, -, hom⟩ := hG
  haveI : DecompositionMonoid (BinaryRing p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (BinaryRing p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (BinaryRing p); exact inferInstance)
  have hL : ∀ f g : AuxPoly p, twistedDeriv p b (f * g) = twistedDeriv p b f * g + f * twistedDeriv p b g :=
    fun f g => (isWeightedHomogeneous_35 p a b 0 f g).2.2.1
  let MulIdentityElimBoundCondition : AuxPoly p →+ AuxPoly p := AddMonoidHom.mk' (twistedDeriv p b) (fun f g => (isWeightedHomogeneous_35 p a b 0 f g).2.2.2)
  have hNCImpl : ∀ x : BinaryRing p, twistedDeriv p b (Polynomial.C x) = Polynomial.C (pderiv 0 x) := by
    intro x
    simp [twistedDeriv, Polynomial.sum_C_index, Polynomial.monomial_zero_left]
  have hN1 : twistedDeriv p b 1 = 0 := by simpa using hNCImpl 1
  have hExpEqBy_7 : ∀ j : ℕ, twistedDeriv p b (om ^ (j + 1)) = ((j : AuxPoly p) + 1) * om ^ j * twistedDeriv p b om := by
    intro j
    induction j with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, hL, ih]
      push_cast
      ring
  set c0 : ℕ → BinaryRing p := fun j => if j ≤ n then c j else 0 with matroidInProof_15
  have hcnImpl : c0 (n + 1) = 0 := by simp [matroidInProof_15]
  have hc0 : ∀ j, h ^ (r - p * j) ∣ c0 j := by
    intro j
    by_cases hj : j ≤ n
    · simp only [matroidInProof_15, hj, if_true]; exact hc j
    · simp only [matroidInProof_15, hj, if_false]; exact dvd_zero _
  have hAevalGtElim : Polynomial.C s * Q = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j := by
    rw [hQ]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [matroidInProof_15, this, if_true]
  have hSumBoundLePow : twistedDeriv p b (∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j) =
      ∑ j ∈ Finset.range (n + 1), (Polynomial.C (pderiv 0 (c0 j)) * om ^ j +
        Polynomial.C (c0 (j + 1)) * ((j : AuxPoly p) + 1) * om ^ j * twistedDeriv p b om) := by
    change MulIdentityElimBoundCondition _ = _
    rw [map_sum]
    simp only [MulIdentityElimBoundCondition, AddMonoidHom.mk'_apply, hL, hNCImpl]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    apply congrArg ((∑ j ∈ Finset.range (n + 1), Polynomial.C (pderiv 0 (c0 j)) * om ^ j) + ·)
    rw [Finset.sum_range_succ', Finset.sum_range_succ, pow_zero, hN1, hcnImpl]
    simp only [mul_zero, add_zero, map_zero, zero_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hExpEqBy_7]; ring
  refine ⟨s * s, w + w, n, fun j => s * pderiv 0 (c0 j) - pderiv 0 s * c0 j +
    s * (((j : BinaryRing p) + 1) * c0 (j + 1) * (h ^ (p - 1) * g)), hs.mul hs, hsh.mul_left hsh, ?_, ?_⟩
  · intro j
    refine dvd_add (dvd_sub (Dvd.dvd.mul_left ?_ _) (Dvd.dvd.mul_left
      (dvd_trans (pow_dvd_pow h (by omega)) (hc0 j)) _)) ?_
    · by_cases hm : r - p * j = 0
      · rw [show r - 1 - p * j = 0 by omega, pow_zero]; exact one_dvd _
      · apply partialPowerDvd
        rw [show r - 1 - p * j + 1 = r - p * j by omega]
        exact hc0 j
    · have hd : h ^ (r - 1 - p * j) ∣ c0 (j + 1) * h ^ (p - 1) := by
        refine dvd_trans ?_ (mul_dvd_mul_right (hc0 (j + 1)) _)
        rw [← pow_add]
        apply pow_dvd_pow
        rw [mul_add, mul_one]
        generalize p * j = q
        omega
      have e : s * (((j : BinaryRing p) + 1) * c0 (j + 1) * (h ^ (p - 1) * g)) =
          (s * ((j : BinaryRing p) + 1) * g) * (c0 (j + 1) * h ^ (p - 1)) := by ring
      rw [e]
      exact Dvd.dvd.mul_left hd _
  · calc Polynomial.C (s * s) * twistedDeriv p b Q
        = Polynomial.C s * twistedDeriv p b (Polynomial.C s * Q) -
            Polynomial.C (pderiv 0 s) * (Polynomial.C s * Q) := by
          rw [hL, hNCImpl, map_mul]; ring
      _ = Polynomial.C s * twistedDeriv p b (∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j) -
            Polynomial.C (pderiv 0 s) * ∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j := by
          rw [hAevalGtElim]
      _ = _ := by
          rw [hSumBoundLePow, hom, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_one]
          ring
end Arithmetic.Roth.WittDerivationOperator
end
end

/- P.M32204 → P.AbcPolynomialMethod.WeightedBinaryForms.AdjoinMembershipIso
   直接导入 P.M53251。-/
section
namespace Arithmetic.Roth.WittDerivationOperator
open MvPolynomial
/-- 将支撑指数的权展开为两个自然数乘积之和。 原名 w439130.v447140.w851393.w173535。-/
private theorem supportWeight (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (Arithmetic.Roth.wt a b) m = m 0 * a + m 1 * b := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, Arithmetic.Roth.wt]
/-- 某变量不整除多项式时，支撑中有一项不含该变量。 原名 w439130.v447140.w851393.w869383。-/
private theorem missingCoordinate {R : Type*} [CommSemiring R] {f : MvPolynomial (Fin 2) R} (i : Fin 2)
    (h : ¬ (X i : MvPolynomial (Fin 2) R) ∣ f) : ∃ m ∈ f.support, m i = 0 := by
  by_contra hc
  push_neg at hc
  apply h
  refine ⟨∑ m ∈ f.support, monomial (m - Finsupp.single i 1) (f.coeff m), ?_⟩
  conv_lhs => rw [f.as_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : Finsupp.single i 1 ≤ m := by
    rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.2 (hc m hm)
  rw [show (X i : MvPolynomial (Fin 2) R) = monomial (Finsupp.single i 1) 1 from rfl, monomial_mul, one_mul, add_tsub_cancel_of_le hle]
/-- 分别考察两坐标轴上的纯幂项，用互素性合并整除条件。 原名 w439130.v447140.w851393.w145831。-/
theorem weightProductDivides : WeightProductDvd := by
  intro a b δ Φ hD
  rcases hD.adjoinMembership_2 with ⟨rfl, rfl⟩ | ⟨h0, h1⟩
  · simp
  · obtain ⟨m, hm, hm0⟩ := missingCoordinate 0 h0
    obtain ⟨n, hn, hn1⟩ := missingCoordinate 1 h1
    have e1 := hD.iso (mem_support_iff.1 hm)
    have e2 := hD.iso (mem_support_iff.1 hn)
    rw [supportWeight, hm0] at e1
    rw [supportWeight, hn1] at e2
    have hb : b ∣ δ := ⟨m 1, by rw [← e1]; ring⟩
    have ha : a ∣ δ := ⟨n 0, by rw [← e2]; ring⟩
    exact hD.isRelPrimeBind.mul_dvd_of_dvd_of_dvd ha hb
end Arithmetic.Roth.WittDerivationOperator
end

/- P.M33284 → P.AbcPolynomialMethod.WeightedBinaryForms.MatrixDetApply
   直接导入 P.M53251。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
/-- 迭代 k 次扭曲导数使总权参数减去 k 倍第一变量权。 原名 w439130.v447140.w851393.w517074。-/
theorem iteratedTwistWeight (isWeightedHomogeneous_35 : DerivationRules) {p : ℕ} [Fact p.Prime] {a b E : ℕ} {Q : AuxPoly p}
    (hQ : WeightedCoeffs p a b E Q) (k : ℕ) : WeightedCoeffs p a b (E - k * a) ((twistedDeriv p b)^[k] Q) := by
  induction k with
  | zero => simpa using hQ
  | succ k ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul, ← Nat.sub_sub]
    exact (isWeightedHomogeneous_35 p a b (E - k * a) _ 0).1 ih
/-- 按排列展开行列式，用各行扭曲导数的权控制齐次次数。 原名 w439130.v447140.w851393.w267953。-/
theorem jetDegreeBound (isWeightedHomogeneous_35 : DerivationRules) : JetWeight := by
  intro p _ a b E T Q hQ
  classical
  obtain ⟨w, hw⟩ : ∃ w : ℕ,
      w = (∑ k : Fin (T + 1), (E - (k : ℕ) * a)) - ∑ i : Fin (T + 1), p * (a + b) * (i : ℕ) := ⟨_, rfl⟩
  refine ⟨w, ?_, ?_⟩
  · rw [Matrix.det_apply']
    refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
    by_cases hP : ∏ i, jetMatrix p b T Q (σ i) i = 0
    · rw [hP, mul_zero]
      exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
    have hNeInProof : ∀ i, jetMatrix p b T Q (σ i) i ≠ 0 := fun i => Finset.prod_ne_zero_iff.1 hP i (Finset.mem_univ i)
    have hle : ∀ i : Fin (T + 1), p * (a + b) * (i : ℕ) ≤ E - (σ i : ℕ) * a := fun i =>
      not_lt.1 fun hlt => hNeInProof i ((iteratedTwistWeight isWeightedHomogeneous_35 hQ (σ i) i).2 hlt)
    have hprodImpl := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ (fun i => jetMatrix p b T Q (σ i) i)
      (fun i => (E - (σ i : ℕ) * a) - p * (a + b) * (i : ℕ)) fun i _ => (iteratedTwistWeight isWeightedHomogeneous_35 hQ (σ i) i).1
    have hsum : (∑ i, ((E - (σ i : ℕ) * a) - p * (a + b) * (i : ℕ))) = w := by
      rw [Finset.sum_tsub_distrib _ (fun i _ => hle i),
        Equiv.sum_comp σ (fun k : Fin (T + 1) => E - (k : ℕ) * a), hw]
    rw [hsum] at hprodImpl
    have hC := (MvPolynomial.isWeightedHomogeneous_C (Arithmetic.Roth.wt a b)
      (((Equiv.Perm.sign σ : ℤ) : PrimeClosure p))).mul hprodImpl
    rw [zero_add, map_intCast] at hC
    exact hC
  · rw [hw, ← Fin.sum_univ_eq_sum_range (fun j => E - p * (a + b) * j)]
    calc _ ≤ (∑ _k : Fin (T + 1), E) - ∑ i : Fin (T + 1), p * (a + b) * (i : ℕ) :=
          Nat.sub_le_sub_right (Finset.sum_le_sum fun k _ => Nat.sub_le _ _) _
      _ ≤ ∑ j : Fin (T + 1), (E - p * (a + b) * (j : ℕ)) := by
        rw [tsub_le_iff_right, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => le_tsub_add
end Arithmetic.Roth.WittDerivationOperator
end
end

/- P.M33950 → P.AbcPolynomialMethod.WeightedBinaryForms.HaveIDecompositionMonoid3
   直接导入 P.M53251。-/
section
namespace Arithmetic.Roth.WittDerivationOperator
/-- 与非零斜率的一次式复合为零时，原多项式必为零。 原名 w439130.v447140.w851393.w962802。-/
private theorem linearCompInjective {R : Type} [CommRing R] [IsDomain R] {u v : R} (hu : u ≠ 0)
    {D : Polynomial R} (hD : D.comp (Polynomial.C u * Polynomial.X + Polynomial.C v) = 0) : D = 0 := by
  by_contra hNeInProof
  have hdegImpl : (Polynomial.C u * Polynomial.X + Polynomial.C v).natDegree = 1 := Polynomial.natDegree_linear hu
  have hlinImpl : (Polynomial.C u * Polynomial.X + Polynomial.C v).leadingCoeff = u := by
    first
      | exact Polynomial.leadingCoeff_linear hu
      | (rw [Polynomial.leadingCoeff, hdegImpl]; simp)
  have hlc := Polynomial.leadingCoeff_comp (p := D) (q := Polynomial.C u * Polynomial.X + Polynomial.C v)
    (by rw [hdegImpl]; exact one_ne_zero)
  rw [hD, Polynomial.leadingCoeff_zero, hlinImpl] at hlc
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hNeInProof) (pow_ne_zero _ hu) hlc.symm
/-- 消去与指定底数互素的乘子，保持幂整除关系。 原名 w439130.v447140.w851393.w321384。-/
private theorem cancelShiftFactor {R : Type} [CommRing R] [DecompositionMonoid R] {x h y : R} (m : ℕ)
    (hx : IsRelPrime x h) (hd : h ^ m ∣ x * y) : h ^ m ∣ y := by
  have hp : IsRelPrime (h ^ m) x := by
    first
      | exact hx.symm.pow_left
      | exact IsRelPrime.pow_left hx.symm
  first
    | exact hp.dvd_of_dvd_mul_left hd
    | exact hp.dvd_of_dvd_mul_right hd
    | exact hp.dvd_of_dvd_mul_left (by rwa [mul_comm] at hd)
    | exact hp.dvd_of_dvd_mul_right (by rwa [mul_comm] at hd)
/-- 比较一次式展开系数并约去互素项，得到逐项整除性。 原名 w439130.v447140.w851393.w359138。-/
theorem shiftedFactors : ShiftedCoeffFactors := by
  classical
  intro p _ a b r T h u v c Q hu overIndep_2 decompositionMonoidInProof hc j hj
  haveI : DecompositionMonoid (BinaryRing p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (BinaryRing p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (BinaryRing p); exact inferInstance)
  obtain ⟨s, w, n, c', -, hs, hAlgebraMapEqSubmodule, hSMemQ⟩ := overIndep_2
  by_cases hu0 : u = 0
  · have hh : IsUnit h := hu (by rw [hu0]; exact dvd_zero h) dvd_rfl
    exact (hh.pow _).dvd
  have key : (∑ i ∈ Finset.range (T + 1), Polynomial.C (s * c i) * Polynomial.X ^ i -
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (u ^ T * c' i) * Polynomial.X ^ i : AuxPoly p) = 0 := by
    apply linearCompInjective (v := v) hu0
    simp only [Polynomial.comp, Polynomial.eval₂_sub, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← hc, ← hSMemQ]
    ring
  have hj' := congrArg (fun P : AuxPoly p => P.coeff j) key
  simp only [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range, Polynomial.coeff_zero] at hj'
  rw [if_pos (Nat.lt_succ_of_le hj), sub_eq_zero] at hj'
  have hdivImpl : h ^ (r - p * j) ∣ s * c j := by
    rw [hj']
    split_ifs
    · exact Dvd.dvd.mul_left (hAlgebraMapEqSubmodule j) _
    · exact dvd_zero _
  exact cancelShiftFactor (r - p * j) hs hdivImpl
end Arithmetic.Roth.WittDerivationOperator
end

/- P.M36091 → P.AbcPolynomialMethod.WeightedBinaryForms.PderivIdentityPowSucc
   直接导入 P.M53251。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open APF APF.PPM.WCP MvPolynomial
section
variable {p : ℕ} [Fact p.Prime]
/-- 在特征 p 下，整数的像取 p 次幂不变。 原名 w439130.v447140.w851393.w839749。-/
theorem frobeniusInt {R : Type*} [CommRing R] [CharP R p] (z : ℤ) : (z : R) ^ p = z := by
  refine Int.induction_on z ?_ ?_ ?_
  · simp [zero_pow (Fact.out : p.Prime).ne_zero]
  · intro n ih
    push_cast at ih ⊢
    rw [add_pow_char, ih, one_pow]
  · intro n ih
    push_cast at ih ⊢
    rw [sub_pow_char, ih, one_pow]
/-- 在特征 p 下，自然数的像取 p 次幂不变。 原名 w439130.v447140.w851393.w419542。-/
theorem frobeniusNat {R : Type*} [CommRing R] [CharP R p] (n : ℕ) : (n : R) ^ p = n := by
  have h := frobeniusInt (p := p) (R := R) (n : ℤ)
  simpa using h
/-- 变量替换成 p 次幂后，用链式法则计算第一偏导。 原名 w439130.v447140.w851393.w579035。-/
theorem partialExpand {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    pderiv 0 (expand p f) = (p : MvPolynomial (Fin 2) R) * X 0 ^ (p - 1) * expand p (pderiv 0 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add, mul_add]
  | mul_X f n ih =>
    by_cases h : n = 0
    · subst h
      simp [Derivation.leibniz, Derivation.leibniz_pow, ih, nsmul_eq_mul, smul_eq_mul] <;> ring
    · simp [Derivation.leibniz, Derivation.leibniz_pow, ih, nsmul_eq_mul, smul_eq_mul, pderiv_X,
        Pi.single_apply, h] <;> ring
/-- 偏导与系数环同态的作用交换。 原名 w439130.v447140.w851393.w598999。-/
theorem partialMap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (i : Fin 2)
    (f : MvPolynomial (Fin 2) R) : pderiv i (map φ f) = map φ (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f n ih =>
    by_cases h : n = i
    · subst h
      simp [Derivation.leibniz, ih]
    · simp [Derivation.leibniz, ih, pderiv_X, Pi.single_apply, h]
/-- 正特征下，任意多项式的 p 次幂的偏导为零。 原名 w439130.v447140.w851393.w200732。-/
theorem partialFrobenius (i : Fin 2) (f : BinaryRing p) : pderiv i (f ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
/-- 将变量换成 p 次幂后约化，等于约化后对全式取 p 次幂。 原名 w439130.v447140.w851393.w570907。-/
theorem reduceExpansion {S : Type*} [CommRing S] [CharP S p] (f : MvPolynomial (Fin 2) ℤ) :
    map (Int.castRingHom S) (expand p f) = map (Int.castRingHom S) f ^ p := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [expand_C, map_C, eq_intCast, ← C_pow, frobeniusInt]
  | add f g hf hg => simp only [map_add, hf, hg, add_pow_char]
  | mul_X f n ih => simp only [map_mul, expand_X, ih, map_pow, map_X, mul_pow]
/-- 恢复误差项的素数因子，得到变量升幂与全式乘方的差。 原名 w439130.v447140.w851393.w187332。-/
theorem recoverExpansionError (Ψ : MvPolynomial (Fin 2) ℤ) :
    (p : MvPolynomial (Fin 2) ℤ) * frobeniusError p Ψ = expand p Ψ - Ψ ^ p := by
  set F := expand p Ψ - Ψ ^ p with hF
  have hdvd : ∀ m, (p : ℤ) ∣ F.coeff m := by
    intro m
    have h0 : map (Int.castRingHom (ZMod p)) F = 0 := by
      rw [hF, map_sub, map_pow, reduceExpansion, sub_self]
    have h1 := congrArg (fun q : MvPolynomial (Fin 2) (ZMod p) => q.coeff m) h0
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, eq_intCast] at h1
    exact (CharP.intCast_eq_zero_iff (ZMod p) p _).mp h1
  rw [frobeniusError, ← hF, Finset.mul_sum]
  conv_rhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p, C_mul_monomial, Int.mul_ediv_cancel' (hdvd m)]
/-- 求约化误差的偏导，将结果写为原式与偏导的幂的组合。 原名 w439130.v447140.w851393.w057602。-/
theorem partialError (Ψ : MvPolynomial (Fin 2) ℤ) :
    pderiv 0 (reduceError p Ψ) = X 0 ^ (p - 1) * pderiv 0 (reduceForm p Ψ) ^ p - reduceForm p Ψ ^ (p - 1) * pderiv 0 (reduceForm p Ψ) := by
  have hp0 : (p : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
    rw [← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p]
    exact fun h => (Fact.out : p.Prime).ne_zero (by exact_mod_cast (C_eq_zero.mp h))
  have hZImpl : pderiv 0 (frobeniusError p Ψ) = X 0 ^ (p - 1) * expand p (pderiv 0 Ψ) - Ψ ^ (p - 1) * pderiv 0 Ψ := by
    apply mul_left_cancel₀ hp0
    have h := congrArg (pderiv 0) (recoverExpansionError (p := p) Ψ)
    rw [← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p, pderiv_C_mul, map_natCast, map_sub,
      partialExpand, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    rw [h]
    ring
  simp only [reduceError, reduceForm, partialMap, hZImpl, map_sub, map_mul, map_pow, map_X, reduceExpansion]
/-- 由两系数的偏导和扭曲项写出一次式的扭曲导数。 原名 w439130.v447140.w851393.w938715。-/
theorem twistLinear (b : ℕ) (u v : BinaryRing p) :
    twistedDeriv p b (Polynomial.C u * Polynomial.X + Polynomial.C v) =
      Polynomial.C (pderiv 0 u) * Polynomial.X +
        Polynomial.C (pderiv 0 v - C (b : PrimeClosure p) * X 1 ^ p * X 0 ^ (p - 1) * u) := by
  have hsum : (Polynomial.C u * Polynomial.X + Polynomial.C v).sum
      (fun j q => Polynomial.monomial j (pderiv 0 q)) =
      Polynomial.C (pderiv 0 u) * Polynomial.X + Polynomial.C (pderiv 0 v) := by
    rw [Polynomial.sum_add_index _ _ (fun j q => Polynomial.monomial j (pderiv 0 q)) (fun _ => by simp)
      (fun _ _ _ => by simp [map_add]), Polynomial.C_mul_X_eq_monomial,
      Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_C_index (by simp)]
    simp only [← Polynomial.C_mul_X_eq_monomial, Polynomial.monomial_zero_left]
  rw [twistedDeriv, hsum]
  simp [Polynomial.C_sub, Polynomial.C_mul] <;> ring
/-- 约化整系数式保留两变量的齐次权。 原名 w439130.v447140.w851393.w690772。-/
theorem homogeneousReduction {a b d : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ}
    (hΨ : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Ψ d) :
    (reduceForm p Ψ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) d := by
  intro m hm
  rw [reduceForm, MvPolynomial.coeff_map] at hm
  apply hΨ
  intro h0
  rw [h0, map_zero] at hm
  exact hm rfl
/-- 把二元欧拉公式提升到素数次幂。 原名 w439130.v447140.w851393.w035239。-/
theorem eulerPower {a b δ : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ} (hΨ : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Ψ δ) :
    (a : BinaryRing p) * X 0 ^ p * pderiv 0 (reduceForm p Ψ) ^ p + (b : BinaryRing p) * X 1 ^ p * pderiv 1 (reduceForm p Ψ) ^ p =
      (δ : BinaryRing p) * reduceForm p Ψ ^ p := by
  have h := (homogeneousReduction (p := p) hΨ).sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_two, Arithmetic.Roth.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    nsmul_eq_mul] at h
  have h2 := congrArg (· ^ p) h
  simp only [add_pow_char, mul_pow, frobeniusNat] at h2
  linear_combination h2
/-- 用误差偏导公式和欧拉恒等式计算方向辅助式的导数。 原名 w439130.v447140.w851393.w632209。-/
theorem derivativeOfLinear : LinearDerivativeLaw := by
  intro p _ a b δ Ψ
  have hc := partialError (p := p) Ψ
  have hpowImpl : reduceForm p Ψ ^ p = reduceForm p Ψ ^ (p - 1) * reduceForm p Ψ := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
  have hB : ∀ f : BinaryRing p, pderiv 0 (C (b : PrimeClosure p) * X 1 ^ p * f) = C (b : PrimeClosure p) * X 1 ^ p * pderiv 0 f := by
    intro f
    simp only [Derivation.leibniz, partialFrobenius, pderiv_C, smul_zero, add_zero, zero_add, smul_eq_mul]
    ring
  have hA : ∀ f : BinaryRing p, pderiv 0 (C (a : PrimeClosure p) * X 0 ^ p * f) = C (a : PrimeClosure p) * X 0 ^ p * pderiv 0 f := by
    intro f
    simp only [Derivation.leibniz, partialFrobenius, pderiv_C, smul_zero, add_zero, zero_add, smul_eq_mul]
    ring
  refine ⟨?_, fun hΨ l m => ?_⟩
  · rw [firstLinear, twistLinear, partialFrobenius, hB, hc]
    simp only [map_zero, zero_mul, zero_add]
    rw [← Polynomial.C_neg]
    congr 1
    ring
  · set l' : BinaryRing p := C (algebraMap (ZMod p) (PrimeClosure p) l) with hl
    set m' : BinaryRing p := C (algebraMap (ZMod p) (PrimeClosure p) m) with hm
    have hD : directionalLinear p a b l m Ψ = Polynomial.C (l' * pderiv 0 (reduceForm p Ψ) ^ p + m' * pderiv 1 (reduceForm p Ψ) ^ p) *
        Polynomial.X + Polynomial.C (l' * (C (b : PrimeClosure p) * X 1 ^ p * reduceError p Ψ) -
          m' * (C (a : PrimeClosure p) * X 0 ^ p * reduceError p Ψ)) := by
      simp only [directionalLinear, firstLinear, secondLinear, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_sub]
      ring
    have hu : pderiv 0 (l' * pderiv 0 (reduceForm p Ψ) ^ p + m' * pderiv 1 (reduceForm p Ψ) ^ p) = 0 := by
      simp only [map_add, Derivation.leibniz, partialFrobenius, hl, hm, pderiv_C, smul_zero, add_zero]
    have hvAux : pderiv 0 (l' * (C (b : PrimeClosure p) * X 1 ^ p * reduceError p Ψ) - m' * (C (a : PrimeClosure p) * X 0 ^ p * reduceError p Ψ)) =
        l' * (C (b : PrimeClosure p) * X 1 ^ p * pderiv 0 (reduceError p Ψ)) - m' * (C (a : PrimeClosure p) * X 0 ^ p * pderiv 0 (reduceError p Ψ)) := by
      simp only [map_sub, Derivation.leibniz, hl, hm, pderiv_C, partialFrobenius, smul_zero, add_zero, zero_add,
        smul_eq_mul]
      ring
    have hE : C (a : PrimeClosure p) * X 0 ^ p * pderiv 0 (reduceForm p Ψ) ^ p + C (b : PrimeClosure p) * X 1 ^ p * pderiv 1 (reduceForm p Ψ) ^ p =
        C (δ : PrimeClosure p) * reduceForm p Ψ ^ p := by
      simpa only [map_natCast] using eulerPower (p := p) hΨ
    refine ⟨-(l' * (C (b : PrimeClosure p) * X 1 ^ p) * pderiv 0 (reduceForm p Ψ)) +
      m' * (C (a : PrimeClosure p) * X 0 ^ p) * pderiv 0 (reduceForm p Ψ) - m' * X 0 ^ (p - 1) * C (δ : PrimeClosure p) * reduceForm p Ψ, ?_⟩
    rw [hD, twistLinear, hu, hvAux, hc]
    simp only [map_zero, zero_mul, zero_add]
    congr 1
    linear_combination (-(m' * X 0 ^ (p - 1))) * hE - m' * X 0 ^ (p - 1) * C (δ : PrimeClosure p) * hpowImpl
end
end Arithmetic.Roth.WittDerivationOperator
end
end

/- P.M37631 → P.AbcPolynomialMethod.WeightedBinaryForms.SumPolynomial
   直接导入 P.M53251。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open MvPolynomial
namespace DerivationCycle
/-- 将末次作用从迭代中提出。 原名 w439130.v447140.w851393.w567037.w987510。-/
theorem iterateLast {α : Type*} (f : α → α) (n : ℕ) (x : α) : f^[n + 1] x = f (f^[n] x) :=
  Function.iterate_succ_apply' f n x
/-- 将首次作用从迭代中提出。 原名 w439130.v447140.w851393.w567037.w017977。-/
theorem iterateFirst {α : Type*} (f : α → α) (n : ℕ) (x : α) : f^[n + 1] x = f^[n] (f x) :=
  Function.iterate_succ_apply f n x
/-- 由一次可加性归纳得出任意迭代可加。 原名 w439130.v447140.w851393.w567037.v520641。-/
theorem iterateAdd {R : Type*} [CommRing R] (d : R → R) (haddImpl : ∀ x y, d (x + y) = d x + d y) (n : ℕ)
    (x y : R) : d^[n] (x + y) = d^[n] x + d^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterateLast, ih, haddImpl, iterateLast, iterateLast]
/-- 按两因子的求导次数之和展开乘积的高阶导数。 原名 w439130.v447140.w851393.w567037.v349721。-/
theorem iteratedLeibniz {R : Type*} [CommRing R] (d : R → R) (haddImpl : ∀ x y, d (x + y) = d x + d y)
    (hmul : ∀ x y, d (x * y) = d x * y + x * d y) (n : ℕ) (x y : R) :
    d^[n] (x * y) = ∑ ijImpl ∈ Finset.HasAntidiagonal.antidiagonal n, n.choose ijImpl.1 • (d^[ijImpl.1] x * d^[ijImpl.2] y) := by
  have hsum : ∀ (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → R), d (∑ i ∈ s, F i) = ∑ i ∈ s, d (F i) :=
    fun s F => map_sum (AddMonoidHom.mk' d haddImpl) F s
  have hsmulImpl : ∀ (k : ℕ) (z : R), d (k • z) = k • d z := fun k z => map_nsmul (AddMonoidHom.mk' d haddImpl) k z
  have hs : ∀ (k : ℕ) (z : R), d (d^[k] z) = d^[k + 1] z := fun k z => (iterateLast d k z).symm
  induction n with
  | zero => simp
  | succ n ih =>
    have key := Finset.sum_antidiagonal_choose_succ_nsmul (M := R) (fun i j => d^[i] x * d^[j] y) n
    rw [key, iterateLast, ih, hsum]
    simp only [hsmulImpl, hmul, smul_add, Finset.sum_add_distrib, hs]
    refine (add_comm _ _).trans ?_
    congr 1
    exact Finset.sum_congr rfl fun ijImpl hij => by
      rw [Nat.choose_symm_of_eq_add (Finset.HasAntidiagonal.mem_antidiagonal.mp hij).symm]
/-- 当中间二项式系数作用为零时，素数次迭代仍满足乘积法则。 原名 w439130.v447140.w851393.w567037.w372706。-/
theorem primeLeibniz {R : Type*} [CommRing R] (d : R → R) (haddImpl : ∀ x y, d (x + y) = d x + d y)
    (hmul : ∀ x y, d (x * y) = d x * y + x * d y) (p : ℕ) (hp : p.Prime)
    (hc : ∀ k, 0 < k → k < p → ∀ z : R, p.choose k • z = 0) (x y : R) :
    d^[p] (x * y) = d^[p] x * y + x * d^[p] y := by
  rw [iteratedLeibniz d haddImpl hmul, Finset.sum_eq_add_of_mem (p, 0) (0, p) (by simp) (by simp)
    (by simp [hp.ne_zero])]
  · simp
  · rintro ⟨i, j⟩ hij hNeInProof
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only [ne_eq, Prod.mk.injEq] at hNeInProof
    exact hc i (by omega) (by omega) _
section
variable (p : ℕ) [Fact p.Prime] (b : ℕ)
/-- 保持辅助变量次数不变，对各系数求第一偏导。 原名 w439130.v447140.w851393.w567037.w440979。-/
def coeffDeriv (f : AuxPoly p) : AuxPoly p := f.sum fun j q => Polynomial.monomial j (pderiv 0 q)
/-- 逐系数导数的第 n 项就是原第 n 项的偏导。 原名 w439130.v447140.w851393.w567037.w585585。-/
theorem coeffDerivAt (f : AuxPoly p) (n : ℕ) : (coeffDeriv p f).coeff n = pderiv 0 (f.coeff n) := by
  rw [coeffDeriv, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq', Polynomial.mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> first | rfl | simp [h] | simp_all
/-- 逐系数求导与多项式加法相容。 原名 w439130.v447140.w851393.w567037.w717439。-/
theorem coeffDerivAdd (f g : AuxPoly p) : coeffDeriv p (f + g) = coeffDeriv p f + coeffDeriv p g := by
  ext n
  simp only [coeffDerivAt, Polynomial.coeff_add, map_add]
/-- 逐系数求导满足多项式环的乘积法则。 原名 w439130.v447140.w851393.w567037.w244158。-/
theorem coeffDerivMul (f g : AuxPoly p) :
    coeffDeriv p (f * g) = coeffDeriv p f * g + f * coeffDeriv p g := by
  refine Polynomial.ext fun n => ?_
  simp only [Polynomial.coeff_add, Polynomial.coeff_mul, coeffDerivAt, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  refine (add_comm _ _).trans ?_
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring
/-- 逐系数导数在常多项式上等同于普通偏导。 原名 w439130.v447140.w851393.w567037.w953354。-/
theorem coeffDerivConst (q : BinaryRing p) : coeffDeriv p (Polynomial.C q) = Polynomial.C (pderiv 0 q) := by
  ext n
  rw [coeffDerivAt, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp
/-- 逐系数求导将辅助自变量送到零。 原名 w439130.v447140.w851393.w567037.w469959。-/
theorem coeffDerivVar : coeffDeriv p (Polynomial.X : AuxPoly p) = 0 := by
  ext n
  rw [coeffDerivAt, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp
/-- 将扭曲算子拆为系数偏导和一元导数的倍数之差。 原名 w439130.v447140.w851393.w567037.w447113。-/
theorem twistFormula (f : AuxPoly p) : twistedDeriv p b f =
    coeffDeriv p f - Polynomial.C (C (b : PrimeClosure p) * X 1 ^ p * X 0 ^ (p - 1)) * Polynomial.derivative f := rfl
/-- 由两项各自的线性得到扭曲算子的可加性。 原名 w439130.v447140.w851393.w567037.w663943。-/
theorem twistAdditive (f g : AuxPoly p) : twistedDeriv p b (f + g) = twistedDeriv p b f + twistedDeriv p b g := by
  rw [twistFormula, twistFormula, twistFormula, coeffDerivAdd, Polynomial.derivative_add]
  ring
/-- 合并两项的乘积法则得到扭曲导数的乘积公式。 原名 w439130.v447140.w851393.w567037.w755220。-/
theorem twistLeibniz (f g : AuxPoly p) : twistedDeriv p b (f * g) = twistedDeriv p b f * g + f * twistedDeriv p b g := by
  rw [twistFormula, twistFormula, twistFormula, coeffDerivMul, Polynomial.derivative_mul]
  ring
/-- 计算扭曲算子在常多项式上的值。 原名 w439130.v447140.w851393.w567037.w751648。-/
theorem twistConst (q : BinaryRing p) : twistedDeriv p b (Polynomial.C q) = Polynomial.C (pderiv 0 q) := by
  rw [twistFormula, coeffDerivConst, Polynomial.derivative_C, mul_zero, sub_zero]
/-- 辅助自变量的扭曲导数是指定单项式的负值。 原名 w439130.v447140.w851393.w567037.w785742。-/
theorem twistVariable : twistedDeriv p b Polynomial.X = -Polynomial.C (C (b : PrimeClosure p) * X 1 ^ p * X 0 ^ (p - 1)) := by
  rw [twistFormula, coeffDerivVar, Polynomial.derivative_X, mul_one, zero_sub]
/-- 对常多项式迭代扭曲导数，只需迭代第一偏导。 原名 w439130.v447140.w851393.w567037.w223007。-/
theorem twistIterateConst (n : ℕ) (q : BinaryRing p) :
    (twistedDeriv p b)^[n] (Polynomial.C q) =
      Polynomial.C ((⇑(pderiv 0 : Derivation (PrimeClosure p) (BinaryRing p) (BinaryRing p)))^[n] q) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterateLast, ih, twistConst, iterateLast]
/-- 偏导为零的因子可以从迭代偏导中提出。 原名 w439130.v447140.w851393.w567037.w156011。-/
theorem iterateFactor (c q : BinaryRing p) (hc : pderiv 0 c = 0) (n : ℕ) :
    (⇑(pderiv 0 : Derivation (PrimeClosure p) (BinaryRing p) (BinaryRing p)))^[n] (c * q) =
      c * (⇑(pderiv 0 : Derivation (PrimeClosure p) (BinaryRing p) (BinaryRing p)))^[n] q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterateLast, ih, Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul,
      iterateLast]
/-- 给出第一变量的正整数次幂的偏导公式。 原名 w439130.v447140.w851393.w567037.w766876。-/
theorem partialPower (m : ℕ) : pderiv 0 (X 0 ^ (m + 1) : BinaryRing p) = ((m : BinaryRing p) + 1) * X 0 ^ m := by
  simp [Derivation.leibniz_pow, pderiv_X_self, nsmul_eq_mul]
/-- 对变量幂求与指数相同次数的偏导得到阶乘。 原名 w439130.v447140.w851393.w567037.w325249。-/
theorem partialFactorial (m : ℕ) :
    (⇑(pderiv 0 : Derivation (PrimeClosure p) (BinaryRing p) (BinaryRing p)))^[m] (X 0 ^ m) = (m.factorial : BinaryRing p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterateFirst, partialPower, iterateFactor p _ _ (by simp), ih,
      Nat.factorial_succ]
    push_cast
    ring
/-- 任一变量连续求两次第一偏导都得零。 原名 w439130.v447140.w851393.w567037.w942348。-/
theorem secondPartialVar (i : Fin 2) : pderiv 0 (pderiv 0 (X i : BinaryRing p)) = 0 := by
  by_cases h : i = 0
  · subst h
    simp [pderiv_X_self]
  · simp [pderiv_X, Pi.single_apply, h]
/-- 二次偏导为零时，p 次偏导也为零。 原名 w439130.v447140.w851393.w567037.w027860。-/
theorem primePartialZero (q : BinaryRing p) (hq : pderiv 0 (pderiv 0 q) = 0) :
    (⇑(pderiv 0 : Derivation (PrimeClosure p) (BinaryRing p) (BinaryRing p)))^[p] q = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have h : ∀ n, (⇑(pderiv 0 : Derivation (PrimeClosure p) (BinaryRing p) (BinaryRing p)))^[n + 1 + 1] q = 0 := fun n => by
    rw [iterateFirst, iterateFirst, hq]
    exact Function.iterate_fixed (map_zero _) n
  have h2 := h (p - 2)
  rwa [show p - 2 + 1 + 1 = p by omega] at h2
/-- 由威尔逊定理求特征 p 下前 p 减一项的阶乘。 原名 w439130.v447140.w851393.w567037.w320458。-/
theorem wilsonFactorial : (((p - 1).factorial : ℕ) : BinaryRing p) = -1 := by
  have hK : (((p - 1).factorial : ℕ) : PrimeClosure p) = -1 := by
    rw [← map_natCast (algebraMap (ZMod p) (PrimeClosure p)), ZMod.wilsons_lemma, map_neg, map_one]
  have hC : (((p - 1).factorial : ℕ) : BinaryRing p) = C (((p - 1).factorial : ℕ) : PrimeClosure p) := by simp
  rw [hC, hK, map_neg, map_one]
/-- 素数阶的中间二项式系数在辅助多项式环中作用为零。 原名 w439130.v447140.w851393.w567037.w153731。-/
theorem middleBinomialZero (k : ℕ) (hk : 0 < k) (hkp : k < p) (z : AuxPoly p) : p.choose k • z = 0 := by
  have h0 : ((p.choose k : ℕ) : PrimeClosure p) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) (PrimeClosure p)),
      (CharP.cast_eq_zero_iff (ZMod p) p _).mpr ((Fact.out : p.Prime).dvd_choose_self hk.ne' hkp), map_zero]
  have h1 : ((p.choose k : ℕ) : AuxPoly p) = Polynomial.C (C ((p.choose k : ℕ) : PrimeClosure p)) := by simp
  rw [nsmul_eq_mul, h1, h0, map_zero, map_zero, zero_mul]
/-- 扭曲导数的 p 次迭代保持加法。 原名 w439130.v447140.w851393.w567037.w827502。-/
theorem cycleAdd (x y : AuxPoly p) :
    (twistedDeriv p b)^[p] (x + y) = (twistedDeriv p b)^[p] x + (twistedDeriv p b)^[p] y :=
  iterateAdd (twistedDeriv p b) (twistAdditive p b) p x y
/-- 由中间项消失推出 p 次迭代也满足乘积法则。 原名 w439130.v447140.w851393.w567037.w328960。-/
theorem cycleMul (x y : AuxPoly p) :
    (twistedDeriv p b)^[p] (x * y) = (twistedDeriv p b)^[p] x * y + x * (twistedDeriv p b)^[p] y :=
  primeLeibniz (twistedDeriv p b) (twistAdditive p b) (twistLeibniz p b) p Fact.out (middleBinomialZero p) x y
/-- 扭曲导数的 p 次迭代消去所有常多项式。 原名 w439130.v447140.w851393.w567037.w763824。-/
theorem cycleConst (q : BinaryRing p) : (twistedDeriv p b)^[p] (Polynomial.C q) = 0 := by
  induction q using MvPolynomial.induction_on
  next a => rw [twistIterateConst, primePartialZero p _ (by simp), map_zero]
  next q1Impl q2Impl h1 h2 => rw [map_add Polynomial.C q1Impl q2Impl, cycleAdd, h1, h2, add_zero]
  next q i h =>
    rw [map_mul Polynomial.C q (X i), cycleMul, h, twistIterateConst,
      primePartialZero p _ (secondPartialVar p i), map_zero, zero_mul, mul_zero, add_zero]
/-- 用阶乘同余公式求自变量的 p 次扭曲导数。 原名 w439130.v447140.w851393.w567037.w775080。-/
theorem cycleVariable : (twistedDeriv p b)^[p] Polynomial.X = Polynomial.C (C (b : PrimeClosure p) * X 1 ^ p) := by
  have hp := (Fact.out : p.Prime).one_lt
  have h := iterateFirst (twistedDeriv p b) (p - 1) Polynomial.X
  rw [Nat.sub_add_cancel hp.le] at h
  have hc : pderiv 0 (-(C (b : PrimeClosure p) * X 1 ^ p) : BinaryRing p) = 0 := by
    simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, Pi.single_apply]
  rw [h, twistVariable, ← Polynomial.C_neg, twistIterateConst, ← neg_mul, iterateFactor p _ _ hc,
    partialFactorial, wilsonFactorial, mul_neg_one, neg_neg]
/-- 将自变量的迭代导数公式推广到各个幂。 原名 w439130.v447140.w851393.w567037.w088436。-/
theorem cyclePower (n : ℕ) : (twistedDeriv p b)^[p] (Polynomial.X ^ n) =
    Polynomial.C (C (b : PrimeClosure p) * X 1 ^ p) * Polynomial.derivative (Polynomial.X ^ n : AuxPoly p) := by
  induction n with
  | zero => rw [pow_zero, Polynomial.derivative_one, mul_zero, ← Polynomial.C_1, cycleConst]
  | succ n ih =>
    rw [pow_succ, cycleMul, ih, cycleVariable, Polynomial.derivative_mul, Polynomial.derivative_X]
    ring
end
end DerivationCycle
/-- 由多项式归纳得到 p 次扭曲导数与普通导数之间的公式。 原名 w439130.v447140.w851393.w319801。-/
theorem derivationCycle : DerivationCycle := by
  intro p _ b f
  induction f using Polynomial.induction_on'
  next g h hg hh => rw [DerivationCycle.cycleAdd, hg, hh, Polynomial.derivative_add, mul_add]
  next n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, DerivationCycle.cycleMul, DerivationCycle.cycleConst,
      DerivationCycle.cyclePower, Polynomial.derivative_C_mul]
    ring
end Arithmetic.Roth.WittDerivationOperator
end
end

/- P.M38086 → P.AbcPolynomialMethod.WeightedBinaryForms.HaveIDecompositionMonoid4
   直接导入 P.M53251。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open MvPolynomial
variable {p : ℕ} [Fact p.Prime]
/-- 约化后保留用于方向偏导的加权齐次性。 原名 w439130.v447140.w851393.w324784。-/
private theorem directionReduce {w : Fin 2 → ℕ} {δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous w Φ δ) : IsWeightedHomogeneous w (reduceForm p Φ) δ := by
  intro n hn
  apply hΦ
  intro h0
  apply hn
  simp [reduceForm, coeff_map, h0]
/-- 求偏导将齐次次数减去所选变量的权。 原名 w439130.v447140.w851393.w460279。-/
private theorem directionPartial {w : Fin 2 → ℕ} {φ : BinaryRing p} {δ : ℕ}
    (h : φ.IsWeightedHomogeneous w δ) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (δ - w i) := by
  intro n hn
  rw [coeff_pderiv] at hn
  have h2 := h (left_ne_zero_of_mul hn)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega
/-- 对齐次式作常数缩放仍保持其权。 原名 w439130.v447140.w851393.w877764。-/
private theorem directionScale {w : Fin 2 → ℕ} {φ : BinaryRing p} {δ : ℕ} (c : PrimeClosure p)
    (h : φ.IsWeightedHomogeneous w δ) : (C c * φ).IsWeightedHomogeneous w δ := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact h (right_ne_zero_of_mul hn)
/-- 等权或方向沿坐标轴时，方向偏导是齐次式。 原名 w439130.v447140.w851393.w224781。-/
private theorem directionWeight {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {l m : ZMod p}
    (hΦ : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Φ δ) (hab : a = b ∨ l * m = 0) :
    ∃ w : ℕ, (directional p l m Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w := by
  have h0 := directionPartial (directionReduce (p := p) hΦ) 0
  have h1 := directionPartial (directionReduce (p := p) hΦ) 1
  have e0 : Arithmetic.Roth.wt a b 0 = a := rfl
  have e1 : Arithmetic.Roth.wt a b 1 = b := rfl
  rw [e0] at h0
  rw [e1] at h1
  rcases hab with rfl | hlm
  · exact ⟨_, (directionScale _ h0).add (directionScale _ h1)⟩
  · rcases mul_eq_zero.1 hlm with rfl | rfl
    · refine ⟨δ - b, ?_⟩
      have : directional p 0 m Φ = C (algebraMap (ZMod p) (PrimeClosure p) m) * pderiv 1 (reduceForm p Φ) := by simp [directional]
      rw [this]
      exact directionScale _ h1
    · refine ⟨δ - a, ?_⟩
      have : directional p l 0 Φ = C (algebraMap (ZMod p) (PrimeClosure p) l) * pderiv 0 (reduceForm p Φ) := by simp [directional]
      rw [this]
      exact directionScale _ h0
/-- 方向偏导取素数次幂时，方向系数保持不变。 原名 w439130.v447140.w851393.w995517。-/
private theorem directionPower (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) :
    directional p l m Φ ^ p = C (algebraMap (ZMod p) (PrimeClosure p) l) * pderiv 0 (reduceForm p Φ) ^ p +
      C (algebraMap (ZMod p) (PrimeClosure p) m) * pderiv 1 (reduceForm p Φ) ^ p := by
  haveI : CharP (PrimeClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeClosure p)).injective p
  haveI : CharP (BinaryRing p) p := charP_of_injective_algebraMap (algebraMap (PrimeClosure p) (BinaryRing p)).injective p
  rw [directional, add_pow_char, mul_pow, mul_pow, ← C_pow, ← C_pow, ← map_pow (algebraMap (ZMod p) (PrimeClosure p)),
    ← map_pow (algebraMap (ZMod p) (PrimeClosure p)), ZMod.pow_card, ZMod.pow_card]
/-- 由方向偏导互素及扭曲求导公式得到适配一次式。 原名 w439130.v447140.w851393.w980697。-/
theorem directionAdapted (isWeightedHomogeneous_40 : LinearDerivativeLaw) : DirectionAdapted := by
  intro p _ a b δ Φ l m hΦ hrel hab
  haveI : DecompositionMonoid (BinaryRing p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (BinaryRing p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (BinaryRing p); exact inferInstance)
  obtain ⟨w, hw⟩ := directionWeight (p := p) hΦ hab
  obtain ⟨g, hg⟩ := (isWeightedHomogeneous_40 p a b δ Φ).2 hΦ l m
  refine ⟨directional p l m Φ ^ p,
    C (algebraMap (ZMod p) (PrimeClosure p) l) * (C (b : PrimeClosure p) * X 1 ^ p * reduceError p Φ) -
      C (algebraMap (ZMod p) (PrimeClosure p) m) * (C (a : PrimeClosure p) * X 0 ^ p * reduceError p Φ), g, p • w, ?_, hw.pow p,
    hrel.pow_left, hg⟩
  rw [directionPower, directionalLinear, firstLinear, secondLinear]
  simp only [map_add, map_mul, map_sub, map_neg, map_pow]
  ring
end Arithmetic.Roth.WittDerivationOperator
end
end

/- P.M44218 → P.AbcPolynomialMethod.WeightedBinaryForms.PowDvdPow
   直接导入 P.M53251。-/
section
namespace Arithmetic.Roth.WittDerivationOperator
open MvPolynomial
/-- 乘入因子幂时把相应的整除阶数加到每个展开系数。 原名 w439130.v447140.w851393.w443458。-/
theorem raiseOrderByFactor : OrderFactor := by
  intro p _ a b r k h g om Q hQ
  obtain ⟨s, w, n, c, hs, hrel, hdvd, heq⟩ := hQ
  refine ⟨s, w, n, fun j => h ^ k * g * c j, hs, hrel, fun j => ?_, ?_⟩
  · have hle : r + k - p * j ≤ k + (r - p * j) := by omega
    calc h ^ (r + k - p * j) ∣ h ^ (k + (r - p * j)) := pow_dvd_pow h hle
      _ = h ^ k * h ^ (r - p * j) := pow_add h k _
      _ ∣ h ^ k * g * c j := by
        rw [mul_assoc]; exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (hdvd j) g)
  · calc Polynomial.C s * (Polynomial.C (h ^ k * g) * Q) = Polynomial.C (h ^ k * g) * (Polynomial.C s * Q) := by ring
      _ = _ := by
        rw [heq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_mul]
        ring
end Arithmetic.Roth.WittDerivationOperator
end

/- P.M77233 → P.AbcPolynomialMethod.WeightedBinaryForms.PrimeCondition
   直接导入 P.M53251。-/
section
namespace Arithmetic.Roth.WittDerivationOperator
open MvPolynomial
/-- 构造阶下界为零时所需的一次式展开。 原名 w439130.v447140.w851393.w103192。-/
theorem orderAtZero : OrderZero := by
  intro p _ a b h om Q hom
  obtain ⟨u, v, g, w, rfl, hu, hrel, -⟩ := hom
  classical
  have hpowImpl : ∀ n : ℕ, (u ^ n).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (w * n) := by
    intro n
    induction n with
    | zero => simpa using isWeightedHomogeneous_one (σ := Fin 2) (R := PrimeClosure p) (Arithmetic.Roth.wt a b)
    | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hu
  set N := Q.natDegree
  set Q' : AuxPoly p := ∑ i ∈ Finset.range (N + 1),
    Polynomial.C (Q.coeff i * u ^ (N - i)) * (Polynomial.X - Polynomial.C v) ^ i with hQ'
  have key : Polynomial.eval₂RingHom Polynomial.C (Polynomial.C u * Polynomial.X + Polynomial.C v) Q' =
      Polynomial.C (u ^ N) * Q := by
    rw [hQ']
    simp only [map_sum, map_mul, map_pow, map_sub, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    conv_rhs => rw [Q.as_sum_range_C_mul_X_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [add_sub_cancel_right]
    simp only [map_mul, map_pow, mul_pow]
    rw [← pow_sub_mul_pow (Polynomial.C u) hi']
    ring
  refine ⟨u ^ N, w * N, Q'.natDegree, fun j => Q'.coeff j, hpowImpl N, hrel.pow_left, fun j => by simp, ?_⟩
  rw [← key, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
end Arithmetic.Roth.WittDerivationOperator
end
