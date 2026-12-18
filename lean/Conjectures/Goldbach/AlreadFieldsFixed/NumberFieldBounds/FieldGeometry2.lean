import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.UnipotentAverages2
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.DegreeContinuity
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.DegreeUniformity
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.RankComparison2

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

/-! 选取整数环的基，将有理数上的高斯几何和素数处的作用转移到数域。 利用二元齐次型的消失阶，比较分式的高度与赋值满足限制的素理想之和。 从素数集合的最小元和对数界出发，控制约化产生的误差。 -/

/- P.M29501 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA

/-- 逐步推得条件 PrNeZero82。 -/
theorem partsDep : PrNeZero82 := by
  intro n σ _ _ α γ hNeA a ha k p _ _ W η Λ 𝒥 l hK hη existsCongr hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, hENNRealGt, parts⟩ := CombToNNRealThry.cardBdE3 hNeA ha
  have dep : ∀ (l : Λ) m, subMemL (fun j => CombToNNRealThry.cardBd η Λ a (α, l, j)) (m + 1) ≤
      subMemL (fun j => CombToNNRealThry.cardBd η Λ a (γ, l, j)) m := fun l m => by
    rw [CombToNNRealThry.subMem5, CombToNNRealThry.subMem5]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, limNe 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (CombToNNRealThry.evNIdl E α γ (zMod32 (N v))) (CombToNNRealThry.cardBd η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := CombToNNRealThry.zMod34 (N v)
    simpa only [one_mul, CombToNNRealThry.expEqPoly] using CombToNNRealThry.comb3 hE hNeA 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := CombToNNRealThry.exliftA hs
  simp only [label]
  rw [CombToNNRealThry.expEqPoly, CombToNNRealThry.expEqPoly, CombToNNRealThry.comb3 hE hNeA 𝒥 hβ hχ dep,
      CombToNNRealThry.comb4 𝒥 hE, hENNRealGt,
    CombToNNRealThry.evalIdEqUniv hN fun t => 𝒥.comb (CombToNNRealThry.evNIdl E α γ t) (CombToNNRealThry.cardBd η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := CombToNNRealThry.sumEqCard 𝒥 hE hNeA hK hη existsCongr hl (b := CombToNNRealThry.cardBd η Λ b)
    (fun l m => by simp only [CombToNNRealThry.completionE, CombToNNRealThry.subMem5, hb, sub_self]) hc (parts η Λ)
        (card.symm ▸ hp) s
  have size := (CombToNNRealThry.sumBd29 (Finset.univ.map ⟨_, hN⟩) _ s).trans
      (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
    CombToNNRealThry.combLeCard 𝒥 (CombToNNRealThry.zInfty hE hNeA t) hη existsCongr hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, ResGeo.lo η x ^ 2 * ResGeo.winMass η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (CombToNNRealThry.valNonneg31 hη existsCongr)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := CombToNNRealThry.numNonneg (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (CombToNNRealThry.cardNonneg hη existsCongr hl) (size.trans_eq (nsmul_eq_mul _ _))

  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

end Arithmetic.E.PairUpper
end
end

/- P.M62582 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper

/-- 清除分母后证明条件 ContainsSpecialLinearLamCond。 -/
theorem powBoundCastNonneg : ContainsSpecialLinearLamCond := by
  intro A d n S b C J t hN hB
  have hByEq_5 := hB.hJBound
  have hJ0Aux : (0:ℝ) ≤ J := by linarith
  have hJ1 : (1:ℝ) ≤ J := by linarith
  have hIdealEqBy : (0:ℝ) < J := by linarith
  obtain ⟨_, subIff_4, _⟩ := hB.hPowBd14
  have hn0Aux : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hLog12 : (20:ℝ) ≤ t := by linarith
  have ht1Aux : (1:ℝ) ≤ t := by linarith
  have ht0Aux : (0:ℝ) < t := by linarith
  have hPowEqBy_109 : t ^ 500 ≤ J := by
    have hb := hB.hBBd2
    calc t ^ 500 ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ ht1Aux (by omega)
      _ ≤ J := hB.hPowLeJ_3
  set w : ℝ := J ^ (1/24 : ℝ) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hIdealEqBy _
  have hw1 : 1 ≤ w := Real.one_le_rpow hJ1 (by norm_num)
  have hwJ : w ^ 24 = J := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux]; norm_num
  have vAdd_7 : J ^ (1/4 : ℝ) = w ^ 6 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux]; norm_num
  have hMapDivEq_4 : J ^ (-7/8 : ℝ) = (w ^ 21)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux, ← Real.rpow_neg hJ0Aux]; norm_num
  have hPowEqU : J ^ (-1/3 : ℝ) = (w ^ 8)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux, ← Real.rpow_neg hJ0Aux]; norm_num
  have isLtAux_6 : (S.ratFuncSubmodule : ℝ) ≤ w ^ 6 := by
    rw [hN.ratFuncSubmodule, ← vAdd_7]; exact Nat.floor_le (Real.rpow_nonneg hJ0Aux _)
  have ht2Aux : t ^ 2 ≤ J := le_trans (pow_le_pow_right₀ ht1Aux (by norm_num)) hPowEqBy_109
  have hByEq_2 : S.lamBinEntropy_2 ≤ 5 * J ^ 5 := by
    have hR2Impl : (S.ratFuncSubmodule : ℝ) ^ 2 ≤ J := by
      calc (S.ratFuncSubmodule : ℝ) ^ 2 ≤ (w ^ 6) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) isLtAux_6 2
        _ = w ^ 12 := by ring
        _ ≤ w ^ 24 := pow_le_pow_right₀ hw1 (by norm_num)
        _ = J := hwJ
    have hX : S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 ≤ J ^ 2 := by
      calc S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 ≤ t ^ 2 * (S.ratFuncSubmodule : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hN.c₀ (by positivity)
        _ ≤ J * J := mul_le_mul ht2Aux hR2Impl (by positivity) hJ0Aux
        _ = J ^ 2 := by ring
    have h4 : 4 * J ^ 2 ≤ J ^ 3 := by nlinarith [sq_nonneg J]
    have hJne : J ≠ 0 := hIdealEqBy.ne'
    show 4 * (S.TrdegOverCondition + S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) / S.η ≤ 5 * J ^ 5
    rw [hN.TrdegOverCondition, hN.η, div_le_iff₀ (by positivity)]
    have e : 5 * J ^ 5 * J⁻¹ ^ 2 = 5 * J ^ 3 := by field_simp
    rw [e]
    linarith
  have htrAux : S.algIndepEqZero ≤ 3 * J ^ (-7/8 : ℝ) := by
    rw [hMapDivEq_4]
    show Real.sqrt (8 * S.ratFuncSubmodule * S.η) ≤ _
    rw [hN.η, ← hwJ]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hwne : w ≠ 0 := hw0.ne'
    calc 8 * (S.ratFuncSubmodule : ℝ) * ((w ^ 24)⁻¹) ^ 2 ≤ 8 * w ^ 6 * ((w ^ 24)⁻¹) ^ 2 := by gcongr
      _ = 8 / w ^ 42 := by field_simp
      _ ≤ 9 / w ^ 42 := by gcongr; norm_num
      _ = (3 * (w ^ 21)⁻¹) ^ 2 := by field_simp; ring
  refine ⟨hByEq_2, htrAux, ?_⟩
  intro p hp0 hp
  rw [hPowEqU] at hp
  have hwt : 32 * t ^ 14 ≤ w ^ 8 := by
    have idealMembershipAddBound : (20:ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) hLog12 4
    have h3 : (32 * t ^ 14) ^ 3 ≤ (w ^ 8) ^ 3 := by
      calc (32 * t ^ 14) ^ 3 = 32768 * t ^ 42 := by ring
        _ ≤ t ^ 4 * t ^ 42 := by gcongr; norm_num at idealMembershipAddBound; linarith
        _ = t ^ 46 := by ring
        _ ≤ t ^ 500 := pow_le_pow_right₀ ht1Aux (by norm_num)
        _ ≤ J := hPowEqBy_109
        _ = w ^ 24 := hwJ.symm
        _ = (w ^ 8) ^ 3 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
  have hPowEq_347 : 0 < w ^ 8 := by positivity
  have hPowEqOneLePow_32 : (1:ℝ) ≤ t ^ 14 := one_le_pow₀ ht1Aux
  have hPowEq_381 : (4:ℝ) ≤ w ^ 8 := by linarith
  set q : ℝ := 2 * (w ^ 8)⁻¹ with hq
  have hCastPos : 0 < q := by positivity
  have hByEq_278 : q ≤ 2⁻¹ := by
    calc q = 2 * (w ^ 8)⁻¹ := hq
      _ ≤ 2 * (4:ℝ)⁻¹ := by gcongr
      _ = 2⁻¹ := by norm_num
  have hq1Aux : 1 - q > 0 := by linarith
  have hHp : Real.binEntropy p ≤ Real.binEntropy q :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, le_trans hp hByEq_278⟩ ⟨hCastPos.le, hByEq_278⟩ hp
  have mvPolynomialEval_43 : Real.binEntropy q ≤ q * t + q := by
    unfold Real.binEntropy
    have hA : Real.log q⁻¹ ≤ t := by
      have hInvLtOneOfOneLtEq : q⁻¹ ≤ J := by
        rw [hq, mul_inv, inv_inv, ← hwJ]
        have : w ^ 8 ≤ w ^ 24 := pow_le_pow_right₀ hw1 (by norm_num)
        linarith
      calc Real.log q⁻¹ ≤ Real.log J := Real.log_le_log (inv_pos.mpr hCastPos) hInvLtOneOfOneLtEq
        _ ≤ t := hB.logBd7
    have hB' : (1 - q) * Real.log (1 - q)⁻¹ ≤ q := by
      have h1 := Real.one_sub_inv_le_log_of_pos hq1Aux
      have h2 : (1 - q) * (1 - (1 - q)⁻¹) ≤ (1 - q) * Real.log (1 - q) :=
        mul_le_mul_of_nonneg_left h1 hq1Aux.le
      have h3 : (1 - q) * (1 - (1 - q)⁻¹) = -q := by
        rw [mul_sub, mul_inv_cancel₀ hq1Aux.ne']; ring
      rw [Real.log_inv]
      linarith
    have hA' : q * Real.log q⁻¹ ≤ q * t := mul_le_mul_of_nonneg_left hA hCastPos.le
    linarith
  have hX : Real.binEntropy p + p * (n * S.real18) ≤ 2 * t ^ 2 * (w ^ 8)⁻¹ := by
    rw [hN.real18]
    have hpn : p * (n * (11 * t)) ≤ q * (n * (11 * t)) :=
        mul_le_mul_of_nonneg_right hp (by positivity)
    have httAux : t * (11 * (n : ℝ) + 20) ≤ t * t := mul_le_mul_of_nonneg_left subIff_4 ht0Aux.le
    have hkeyAux : t + 1 + n * (11 * t) ≤ t ^ 2 := by nlinarith
    have hk : q * (t + 1 + n * (11 * t)) ≤ q * t ^ 2 := mul_le_mul_of_nonneg_left hkeyAux hCastPos.le
    have hq2Aux : 2 * t ^ 2 * (w ^ 8)⁻¹ = q * t ^ 2 := by rw [hq]; ring
    rw [hq2Aux]
    nlinarith
  have hsq : Real.sqrt (Real.binEntropy p + p * (n * S.real18)) ≤ 1 / (4 * t ^ 6) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have e1 : 2 * t ^ 2 * (w ^ 8)⁻¹ = (2 * t ^ 2) / w ^ 8 := by ring
    have e2 : (1 / (4 * t ^ 6)) ^ 2 = 1 / (16 * t ^ 12) := by ring
    calc _ ≤ 2 * t ^ 2 * (w ^ 8)⁻¹ := hX
      _ ≤ (1 / (4 * t ^ 6)) ^ 2 := by
        rw [e1, e2, div_le_div_iff₀ hPowEq_347 (by positivity)]
        calc 2 * t ^ 2 * (16 * t ^ 12) = 32 * t ^ 14 := by ring
          _ ≤ w ^ 8 := hwt
          _ = 1 * w ^ 8 := by ring
  show 4 * (S.lam : ℝ) * Real.sqrt (Real.binEntropy p + p * (n * S.real18)) ≤ S.lam / t ^ 6
  have hlam : (0:ℝ) ≤ S.lam := S.lam.2
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc 4 * (S.lam : ℝ) * Real.sqrt (Real.binEntropy p + p * (n * S.real18))
      ≤ 4 * S.lam * (1 / (4 * t ^ 6)) := by gcongr
    _ = S.lam / t ^ 6 := by ring

end Arithmetic.E.PairUpper
end
end

/- P.M59175 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open Arithmetic.E

theorem primesCond_2 : PrimesCond := by
  intro A d n S m m' q q' h hm hqqAux
  obtain ⟨B, hB, hq⟩ := h
  exact ⟨B, hB.trans hm, fun P hP logHt8 => hqqAux P hP (hq P hP logHt8)⟩

theorem hBHq : PrimesCond_2 := by
  classical
  intro A d n S m m' q q' h h'
  obtain ⟨B, hB, hq⟩ := h
  obtain ⟨B', hB', hq'⟩ := h'
  refine ⟨B ∪ B', ?_, fun P hP logHt8 => ?_⟩
  · have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by
      exact_mod_cast Finset.card_union_le B B'
    linarith
  · rw [Finset.mem_union, not_or] at logHt8
    exact ⟨hq P hP logHt8.1, hq' P hP logHt8.2⟩

theorem primesCard : PrimesCardCond_5 := by
  classical
  intro A d n S ι s m r h
  have h' : ∀ i ∈ s, ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.W, P ∉ B → r i P := h
  choose! B hB hr using h'
  refine ⟨s.biUnion B, ?_, fun P hP logHt8 i hi => hr i hi P hP fun hPi =>
      logHt8 (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
  calc ((s.biUnion B).card : ℝ) ≤ ((∑ i ∈ s, (B i).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ i ∈ s, ((B i).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i ∈ s, m := Finset.sum_le_sum hB
    _ = s.card * m := by rw [Finset.sum_const, nsmul_eq_mul]

theorem cardTransLt : PrimesCardCond_6 := by
  classical
  intro A d n S m q h hm
  obtain ⟨B, hB, hq⟩ := h
  have hlt : B.card < S.W.card := by exact_mod_cast hB.trans_lt hm
  obtain ⟨P, hPW, logHt8⟩ : ∃ P ∈ S.W, P ∉ B := by
    by_contra hcon
    push Not at hcon
    exact absurd (Finset.card_le_card fun P hP => hcon P hP) (not_le.2 hlt)
  exact ⟨P, hPW, hq P hPW logHt8⟩

theorem arithmeticAux_110 : PrimesLogCond_6 := by
  intro A d n S q h
  exact ⟨∅, by simp, fun P hP _ => h P hP⟩

theorem filterLeT_2 (S : Finset Nat.Primes) (f : Nat.Primes → ℝ)
    (hf : ∀ P, 0 ≤ f P) {T ε : ℝ}
    (h : ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) ≤ T) :
    ((S.filter fun P => ε < f P).card : ℝ) * (ε * (1 / 2)) ≤ T := by
  classical
  calc _ = (S.filter fun P => ε < f P).card • (ε * (1 / 2)) := (nsmul_eq_mul _ _).symm
    _ ≤ ∑ P ∈ S.filter (fun P => ε < f P), f P * Real.log ((P : ℕ) : ℝ) :=
        Finset.card_nsmul_le_sum _ _ _ fun P hP =>
          mul_le_mul (Finset.mem_filter.1 hP).2.le (APF.Ultralimits.PrimesCard2.logBd26 P.2)
              (by norm_num) (hf P)
    _ ≤ ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
          mul_nonneg (hf P) (Real.log_natCast_nonneg _)
    _ ≤ T := h

theorem filterLeDivIff : PrimesLogCond_7 := by
  classical
  intro A d n S f T ε hf hε hT
  refine ⟨S.W.filter fun P => ε < f P, ?_, fun P hP logHt8 => ?_⟩
  · rw [le_div_iff₀ hε]
    linarith [filterLeT_2 S.W f hf (ε := ε) (hT S.W)]
  · by_contra hcon
    exact logHt8 (Finset.mem_filter.2 ⟨hP, not_le.1 hcon⟩)

/-- 利用外延性证明条件 ExpIsUnitCond。 -/
theorem filterPrimes_3 : ExpIsUnitCond := by
  classical
  intro A d n S u T hu0 logNumField_3
  refine ⟨S.W.filter fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ u, ?_, fun P hP logHt8 => ?_⟩
  · have hc : (S.W.filter fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ u).card ≤
        u.natAbs.primeFactors.card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) (fun P hP => ?_)
        (fun P _ Q _ h => Subtype.ext h)
      have hd := (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).2
      show (P : ℕ) ∈ u.natAbs.primeFactors
      rw [Nat.mem_primeFactors]
      exact ⟨P.2, by simpa using Int.natAbs_dvd_natAbs.2 hd, Int.natAbs_ne_zero.2 hu0⟩
    exact le_trans (by exact_mod_cast hc) (APF.Ultralimits.PrimesCard2.prBd hu0 logNumField_3)
  · have hnd : ¬ ((P : ℕ) : ℤ) ∣ u := fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)
    refine ⟨hnd, ?_⟩
    rw [ZMod.isUnit_intCast_iff_isCoprime]
    push_cast
    exact ((Nat.prime_iff_prime_int.1 P.2).coprime_iff_not_dvd.2 hnd).pow_left

end Arithmetic.E.PairUpper
end
end

/- P.M37072 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open Ultralimits Ultralimits.BddDeg

/-- 证明与多项式有关的存在性结论。 -/
theorem resLim {R : UFTopUnif} (S : IndepH R) (mvPolynomialIff naturalAux_20 : ℕ → ℝ)
    (ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (S.A.res p.2) R.n)
    (lim : Tendsto (fun i => mvPolynomialIff i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (hTendstoGtLam_3 : Tendsto (fun i => naturalAux_20 i / S.lam i) (R.U : Filter ℕ) (𝓝 S.κ₁))
    (zeta : ∀ᶠ p in R.filterPrimes, SmOnePt (ζ p) (mvPolynomialIff p.1) (naturalAux_20 p.1) (S.lam p.1))
    (opTgt : ∀ ε > 0, ∀ᶠ p in R.filterPrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), LocU (fun ω α => E α ω) →
      dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1) :
    ∃ S' : IndepH R, S'.κ = S.κ ∧ S'.κ₁ = S.κ₁ ∧ S'.mvPolynomialIff = mvPolynomialIff ∧
      ∀ q : ∀ p : ℕ × Nat.Primes, ∀ W : ResGeo.ResGG p.2, BotCases (p := p.2) W R.n → Prop,
        (∀ᶠ p in R.filterPrimes, q p _ (ζ p)) → ∀ᶠ p in R.filterPrimes, q p _ (S'.ζ p) :=
  ⟨{ S with
      mvPolynomialIff := mvPolynomialIff
      naturalAux_20 := naturalAux_20
      hTendstoGtLam := lim
      hTendstoGtLam_2 := hTendstoGtLam_3
      ζ := ζ
      lam3 := zeta
      rangeAux_3 := fun _ _ _ k _ hNeA ha hε => SideWindows.filterPrimesLam lim opTgt k hNeA ha hε
      lift := fun z hz j => by
        obtain ⟨L, y, E, size, adm, height, hat, red⟩ := S.lift z hz j
        exact ⟨L, y, E, size, adm, height, hat, SideWindows.distEqFilterPrimes opTgt hat.1 red⟩ },
    rfl, rfl, rfl, fun _ h => h⟩

/-- 选取 S 使 S.κ = (1 - θ ^ 2) / 2。 -/
theorem filterPrimesEq_2 {A : AGG} (d : ArakDeg A) {C} (hA : d.NumMap C) {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1)
    (R : UFTopUnif) : ∃ S : IndepH R, S.κ = (1 - θ ^ 2) / 2 ∧ S.κ₁ = 1 - θ ∧
      ∀ᶠ p in R.filterPrimes, ValMvP (S.ζ p) (S.mvPolynomialIff p.1) := by
  obtain ⟨b, C', Λ, ζ, ζ', hb, both, hκ, hκ₁⟩ := SideWindows.primesRes_3 (andLamBoundGt d hA) R.n h0 h1
  have hT := both.mono fun _ h => h.1
  have largeAux := R.hJA.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  let S : IndepH R := {
    A := A
    d := d
    c₀ := C
    hA := hA
    lam := fun i => lePrimes b (R.J i)
    tendstoGtLam_2 := tendsto_nat_ceil_atTop.comp ((tendstoGtLog_6 (by omega)).comp R.hJA)
    powBd15 := largeAux.mono fun i ht => (le_self_pow₀ (by linarith) (by omega)).trans logBd17
    lamLeExp := by
      filter_upwards [largeAux, R.hJA.eventually (logLePow_6 (b + 1) (by norm_num : (0 : ℝ) < 1 / 20))]
        with i ht le using (logBound_87 ht).trans le
    κ := (1 - θ ^ 2) / 2
    κ₁ := 1 - θ
    hValuePos_7 := by nlinarith
    mvPolynomialIff := fun i => zilberHeights (R.J i) (Λ (R.J i))
    naturalAux_20 := fun i => srMem3 (R.J i) (Λ (R.J i))
    hTendstoGtLam := hκ.comp R.tendstoFilter
    hTendstoGtLam_2 := hκ₁.comp R.tendstoFilter
    ζ := fun p => ζ (R.J p.1) p.2
    lam3 := filterPrimesSubringMembership hT
    rangeAux_3 := fun _ _ _ k _ hNeA ha hε => filterPrimes_5 hT hκ k hNeA ha hε
    lift := fun _ hz j => exliftA hA hb hT hκ hz j }
  have lim := SideWindows.tendstoGtAtTop_36 (g := fun J => zetaA (srMem J) (Λ J)) 2 (fun _ => sq_nonneg _) hκ
    (hT.mono fun _ h => SideWindows.sumBd18 (valNonneg19 h.largeAux).1 (valNonneg19 h.largeAux).2 fun l hl => (h.mem l hl).1)
  have hTendstoGtLam_3 := SideWindows.tendstoGtAtTop_36 (g := fun J => zeta2 (srMem J) (Λ J)) 1 (fun _ => Nat.cast_nonneg _) hκ₁
    (hT.mono fun _ h => by
      simpa only [pow_one] using
        SideWindows.windowSumBounds (valNonneg19 h.largeAux).1 (valNonneg19 h.largeAux).2 fun l hl => (h.mem l hl).1)
  have comapSm3 : ∀ᶠ p in R.filterPrimes, SideWindows.PrNeZeroSide (srMem (R.J p.1)) (Λ (R.J p.1)) (lePrimes b (R.J p.1))
      (ζ' (R.J p.1) p.2) (ζ (R.J p.1) p.2) := by
    filter_upwards [powBoundAux_316, R.tendstoFilterPrimes.eventually (filter3 both)] with p subA h using h.2 p.2 subA.1 subA.2
  have small := (tendstoSubringMembership.const_mul √(2 * R.n)).comp (R.tendstoFilter.comp R.tendstoFilterPrimes)
  rw [mul_zero] at small
  obtain ⟨S', e, e₁, mvPolynomialIff, keep⟩ := resLim S (fun i => zetaA (srMem (R.J i)) (Λ (R.J i)))
    (fun i => zeta2 (srMem (R.J i)) (Λ (R.J i))) (fun p => ζ' (R.J p.1) p.2) (lim.comp R.tendstoFilter)
    (hTendstoGtLam_3.comp R.tendstoFilter) (comapSm3.mono fun _ h => h.lam3) fun ε hε => by
      filter_upwards [comapSm3, small.eventually_le_const hε] with p h le σ _ _ E a hE
      exact (h.opTgt E a hE).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right le (by positivity)) (Nat.cast_nonneg _))
  refine ⟨S', e, e₁, ?_⟩
  rw [mvPolynomialIff]
  exact keep (fun p _ ξ => ValMvP ξ (zetaA (srMem (R.J p.1)) (Λ (R.J p.1)))) (comapSm3.mono fun _ h => h.exact)

end APF.PPM
end
end

/- P.M93477 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits

/-- 给出 leAddRightGood 的逐点定义。 -/
def IndepH.leAddRightGood {R : UFTopUnif} (S : IndepH R) (hn : 0 < R.n) {a b c : ℕ → ℕ}
    (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i)) (hc : R.FilterExp2 (coeffEqSupp c)) :
    DistGtValSubringFilterDepth R a b c :=
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  { toLimitGeometry := S.valLePow3
    distGt := S.distGt hn
    good := S.algebE hn
    hMvPolyLeBound := S.ssAux
    S := S.SSImpl
    distBd116 := S.subLeDist_26
    tendstoGtMvPoly := S.tendstoGtMvPoly
    infLog := S.infLog a c
    valuationSubringEq_4 := S.valuationSubringEq_4
    valueEqZero_252 := S.valueEqZero_252
    valuationSubringEq_3 := S.valuationSubringEq_3 hac hc
    subLeValSubring := S.subLeValSubring
    UnifBd := S.mvPolyLeValSubring h hc
    κ₁ := S.κ₁
    filterLeLog := S.filterLeLog hn }

end APF.Ultralimits
end
end

/- P.M07370 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace APF.PPM
open Ultralimits Ultralimits.IndepH RLat

variable {R : UFTopUnif}

def onePosLeRfl_2 (S : IndepH R) (hn : 0 < R.n) : DistGtValSubringFilterDepth R (fun _ => 1) (fun _ => 1) fun _ => 2 :=
  S.leAddRightGood hn (fun _ => ⟨one_pos, le_rfl, rfl, Nat.coprime_one_left 1⟩) (UFTopUnif.cGt _)

structure Data (X : mat7) (R : UFTopUnif) (τ : Fin 7 → ℝ≥0) where
  S : FSF X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : mat2 R.n → smVarieties
  hElimGt : R.LocMeasureCond_2 Z (zMembership_2 R τ)
  E : ∀ p : ℕ × Nat.Primes, mat2 R.n → MSS → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.FilterPrimesPrimes Z E

namespace Data
variable {X : mat7} {τ : Fin 7 → ℝ≥0} (d : Data X R τ)

abbrev T : IndepH R := d.S.toIndepH
def s : ℝ := √d.T.κ
def mvPEqEval (y : Pt unifOnA) (s t : InrD R.n → ℝ≥0) : d.T.X := existsFiniteDimensionalFinrank (onePosLeRfl_2 d.T d.hn) d.Z y s t
def valA2 (y : Pt unifOnA) : d.T.X := d.mvPEqEval y (fun β => τ β.submatId) 0
def val (x : DepTight (Pt unifOnA) R.n) : d.T.SubGtCarrier := (d.T.supId (d.mvPEqEval x.y x.s x.t)).step (x.β * d.s)
def valPrimes (z : Pt unifOnA) : Set d.T.SubGtCarrier := {U | ∃ V, d.T.idlInc V = U ∧ d.T.valPrimes (d.valA2 z) V}
def ixA (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.SubGtCarrier) : ℝ := d.T.lengthA u (g * d.s) (d.T.matAckMem U) (d.T.matAckMem U') / d.s
def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.mvPolynomialIff p.1)

theorem valuePos_57 : 0 < d.s := Real.sqrt_pos.2 d.T.hValuePos_7
include d in
theorem depthAux_15 : IntLog R τ 0 := depthAux_9 fun l => (d.hτ l).1

variable {y z : Pt unifOnA} {u : ℕ → ℕ} {g : ℝ}

theorem top (hy : IntLog R τ y) : d.T.valLePow3.Top (P₀ R) (d.valA2 y) :=
  topDep (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy valuationSubringEqOne.1 valuationSubringEqOne.2

theorem depEqEq_2 (hy : IntLog R τ y) {s t : InrD R.n → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y β.submatId = 0) : d.mvPEqEval y s t = d.mvPEqEval 0 s t :=
  depEq_20 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy h

theorem addEq_49 (hy : IntLog R τ y) (s s' t t' : InrD R.n → ℝ≥0) :
    d.mvPEqEval y (s + s') (t + t') = (APF.Ultralimits.MetricCone.box (d.mvPEqEval y s t) (d.mvPEqEval y s' t')) :=
  depEq_26 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy s s' t t'

theorem depIdEq (hy : IntLog R τ y) (ξ : ℝ≥0) (s t : InrD R.n → ℝ≥0) : d.mvPEqEval y (ξ • s) (ξ • t) = ξ • d.mvPEqEval y s t :=
  depEq_24 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy ξ s t

theorem valuationEq_59 (hy : IntLog R τ y) (s t : InrD R.n → ℝ≥0) : d.T.D (d.mvPEqEval y s t) = matA (d.mvPEqEval y s t) (d.valA2 y) :=
  depEq_21 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy s t

theorem logE10 (hy : IntLog R τ y) (s t : InrD R.n → ℝ≥0) : matA (d.mvPEqEval y s 0) (d.mvPEqEval y 0 t) = 0 :=
  depEqZero_5 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy s t

theorem mvPEqLam (hy : IntLog R τ y) (t : InrD R.n → ℝ≥0) : d.T.valLePow3.SmMat3 (P₀ R) (d.valA2 y) (d.mvPEqEval y 0 t) :=
  depAux_44 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hElimGt hy valuationSubringEqOne.1 (valuationSubringEqOne.2.symm ▸ one_pos) _ _ _ _

theorem finrankEqGt (hy : IntLog R τ y) (s t : InrD R.n → ℝ≥0) :
    d.T.KillingSm (d.mvPEqEval y s t) fun p => d.T.ζ p (rkE (rkBd p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt s t) :=
  d.T.overEqUnfoldGt (fun α => ⟨_, (finrankEqDep_2 d.hElimGt hy).addGtLog α⟩) (finrankEqGt_2 d.hat) _

theorem mvPolyEqSubtype {x : DepTight (Pt unifOnA) R.n} (hy : IntLog R τ x.y) (hx : x.ElimInr2) :
    Continuous fun c => APF.val ((d.T.supId (d.mvPEqEval x.y x.s x.t)).step c) := by
  refine (d.finrankEqGt hy _ _).continuousGtSupEq (fun e => ?_) ?_
  · have := (depIff_2 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy).1 e
    exact hx.elim (· this.1) (· this.2)
  · filter_upwards [d.S.normal, (finrankEqGt_2 (y := x.y) d.hat).1] with p hp hu using hp _ _ hu

theorem valuationPrimesMembership (x : DepTight (Pt unifOnA) R.n) (hy : IntLog R τ x.y) (hx : x.ElimInr2) : d.val x ∈ d.valPrimes x.y := by
  have e : d.T.indepCond (d.mvPEqEval x.y x.s x.t) (d.valA2 x.y) = d.T.D (d.mvPEqEval x.y x.s x.t) :=
    le_antisymm (d.top hy _) ((d.valuationEq_59 hy _ _).trans_le (d.T.valLePow3.matrixBound_9 _ _ _ valuationSubringEqOne.1))
  obtain ⟨V, hV, h⟩ := rkEqSpan _ (d.mvPolyEqSubtype hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩

theorem valuationPrimesEq (y : Pt ℤ) : d.valPrimes (fun l => (y l : unifOnA)) = d.valPrimes 0 := by
  have e : d.T.valLePow3.ν (P₀ R) (d.valA2 fun l => (y l : unifOnA)) = d.T.valLePow3.ν (P₀ R) (d.valA2 0) :=
    infEq_5 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt d.T.evalIff valuationSubringEqOne.1 valuationSubringEqOne.2 y
  simp only [valPrimes, valuationPrimesIff e]

/-- 用归纳法证明 U ≤ d.val ⟨0, 0, t, 0⟩。 -/
theorem distBd6 (t : InrD R.n → ℝ≥0) (U : d.T.SubGtCarrier) (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  simp only [val, zero_mul] at h ⊢
  have zero : d.mvPEqEval 0 0 0 = 0 := (depIff_2 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt d.depthAux_15).2 ⟨rfl, rfl⟩
  induction t using Pi.single_induction with
  | zero => rw [zero, supEq_8.aevalIff, L2F.stepEqBot, ite_eq_left le_rfl]; exact le_top
  | add f g hf hg =>
    have := d.addEq_49 d.depthAux_15 0 0 f g
    rw [add_zero] at this
    rw [this, supEq_8.box]
    simpa using (le_inf hf hg).trans (L2F.stepBd6 _ _ 0 0)
  | single β ξ =>
    have := d.depIdEq d.depthAux_15 ξ 0 (Pi.single β 1)
    rw [smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
    rw [this, supEq_8.smul]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [RMA.zero_smul', L2F.stepEqBot, ite_eq_left le_rfl]
      exact le_top
    · rw [L2F.stepBd hξ, zero_div]
      exact h β

theorem mulEq_481 (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (V V' : d.T.sa3) :
    d.ixA u g (d.T.idlInc V) (d.T.idlInc V') = d.T.lengthA u (g * d.s) V V' / d.s := by
  rw [ixA, keyBdEq hu (mul_nonneg hg d.valuePos_57.le) (d.T.idealInclusionEqT _) (d.T.idealInclusionEqT _)]

theorem finBd2 (U U' : d.T.SubGtCarrier) (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) :
    d.ixA u g U U' ≤ (valSr.fin u).depth R * g * rel U U' := by
  have := finBd hu (mul_nonneg hg d.valuePos_57.le) (d.T.matAckMem U) (d.T.matAckMem U')
  rw [idealInclusionEqT, idealInclusionEqT] at this
  rw [ixA, div_le_iff₀ d.valuePos_57]
  linarith

theorem addBd25 (U U' hGt_10 : d.T.SubGtCarrier) (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) :
    d.ixA u g U hGt_10 ≤ d.ixA u g U U' + d.ixA u g U' hGt_10 := by
  rw [ixA, ixA, ixA, ← add_div]
  exact div_le_div_of_nonneg_right (tBound_2 hu (mul_nonneg hg d.valuePos_57.le) _ _ _) d.valuePos_57.le

theorem valLeAdd2 (U' : d.T.SubGtCarrier) (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (hz : IntLog R τ z) :
    ∀ U₁ ∈ d.valPrimes z, ∀ U₂ ∈ d.valPrimes z, d.ixA u g (U₁ ⊔ U₂) U' ≤ d.ixA u g U₁ U' + d.ixA u g U₂ U' := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.hyperfilterNeMul.surj U'
  have := h₁.1.addBound_115 h₂.1 hu (mul_nonneg hg d.valuePos_57.le) V'
  rw [(h₁.valuationPrimesEqZero (d.top hz) h₂).2.2, add_zero] at this
  rw [← idealInc, d.mulEq_481 hu hg, d.mulEq_481 hu hg, d.mulEq_481 hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.valuePos_57.le

theorem valLeAdd (U' : d.T.SubGtCarrier) (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (hz : IntLog R τ z) :
    ∀ U₁ ∈ d.valPrimes z, ∀ U₂ ∈ d.valPrimes z, d.ixA u g U' (U₁ ⊓ U₂) ≤ d.ixA u g U' U₁ + d.ixA u g U' U₂ := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.hyperfilterNeMul.surj U'
  have := h₁.1.addBound_124 h₂.1 hu (mul_nonneg hg d.valuePos_57.le) V'
  rw [(h₁.valuationPrimesEqZero (d.top hz) h₂).2.2, add_zero] at this
  rw [← idealInc2, d.mulEq_481 hu hg, d.mulEq_481 hu hg, d.mulEq_481 hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.valuePos_57.le

theorem intSubr (s : InrD R.n → ℝ≥0) (β : ℝ) (hu : (valSr.fin u).SrLam R) (hd : 0 < (valSr.fin u).depth R)
    (h2 : 2 * (valSr.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : IntLog R τ z) (e : z 6 = coeffEqSupp u)
    (hs : ∀ b, s b = if InrD.submatId b = 6 then 1 else 0) : d.ixA u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg (valueNonpos_5 (x := d.mvPEqEval z s 0) (x' := d.mvPEqEval 0 s 0) (β := β * d.s) hu
    (mul_nonneg hg d.valuePos_57.le) (finEq_2 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hz hu hd h2 e hs)
    (d.T.idealInclusionEqT _).le ?_) d.valuePos_57.le
  rw [idealInclusionEqT, ← sub_mul]
  rfl

theorem finLeSum {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ) (ω : Fin 7 → ℝ≥0) (γ : ℝ) (U K : d.T.SubGtCarrier)
    (hu : ∀ f, (valSr.fin (u f)).SrLam R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (valSr.fin (u f)).LinearIndependentCond_2 R (.fin (u f')))
    (hz : IntLog R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (hU : U ∈ d.valPrimes z) (hK : K ∈ d.valPrimes 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω β.submatId, 0⟩) (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω β.submatId, γ⟩ ≤ K) :
    (∑ f, (valSr.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.ixA (u f) (g f) U K := by
  obtain ⟨V, rfl, hV⟩ := hU
  obtain ⟨V', rfl, hV'⟩ := hK
  have inv : d.mvPEqEval z 0 (fun β => ω β.submatId) = d.mvPEqEval 0 0 fun β => ω β.submatId := d.depEqEq_2 hz fun _ => .inl zero_le
  have e : ((APF.Ultralimits.MetricCone.box (d.valA2 z) (d.mvPEqEval 0 0 (fun β => ω β.submatId))) : d.T.X) = (APF.Ultralimits.MetricCone.box (d.valA2 0) (d.mvPEqEval 0 0 fun β => ω β.submatId)) := by
    rw [valA2, valA2, ← d.addEq_49 d.depthAux_15, ← inv, ← d.addEq_49 hz]
    exact d.depEqEq_2 hz fun β => (hω β.submatId).imp (fun h => by simp [h]) And.right
  have hi₀ := d.logE10 d.depthAux_15 (fun β => τ β.submatId) fun β => ω β.submatId
  have h := IndepH.finLeSum (d.top d.depthAux_15) ((d.valuationEq_59 d.depthAux_15 _ _).trans ((MetricCone.matE _ _).trans hi₀)) hi₀.ge
    (d.mvPEqLam d.depthAux_15 _) (inv ▸ d.mvPEqLam hz _) e hV hV' lo hi (u := u) (g := fun f => g f * d.s)
    (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 d.valuePos_57.le⟩) hd
  simp only [fun f => d.mulEq_481 (hu f).1 (hu f).2 V V']
  rw [← Finset.sum_div, le_div_iff₀ d.valuePos_57]
  simp only [← mul_assoc, ← Finset.sum_mul] at h
  linarith

theorem tendstoGtLam_24 : Tendsto (fun p : ℕ × Nat.Primes => d.σ p / d.T.lam p.1) R.filterPrimes (𝓝 d.s) := by
  refine (d.T.hTendstoGtLam.sqrt.comp R.tendstoFilterPrimes).congr fun p => ?_
  simp [σ, Real.sqrt_div']

theorem evalEq_145 {x : sm6 (DepTight (Pt unifOnA) R.n)} (hx : x.ForAllA fun a => IntLog R τ a.y ∧ a.ElimInr2) :
    ∃ V, d.T.idlInc V = x.eval d.val ∧
      d.T.SubalgebraMatrixTendstoLamData V fun p => (x.map (DepTight.map (rkBd p.1 _))).eval (prodGt2 (d.T.ζ p) (d.E p) (d.σ p)) := by
  induction x with
  | atom a =>
    obtain ⟨V, hV, h⟩ := d.valuationPrimesMembership a hx.1 hx.2
    refine ⟨V, hV, (d.finrankEqGt hx.1 a.s a.t).stepGt_5 (d.mvPolyEqSubtype hx.1 hx.2).continuousAt h.1 hV
      (b := fun p => a.β * d.σ p) ?_⟩
    simpa only [mul_div_assoc] using d.tendstoGtLam_24.const_mul a.β
  | sup x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊔ V', by rw [idealInc, hV, hV']; rfl, h.smEqTop h'⟩
  | inf x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊓ V', by rw [idealInc2, hV, hV']; rfl, h.degLeN h'⟩

theorem tendstoGtLam_3 : Tendsto (fun p : ℕ × Nat.Primes => (d.T.lam p.1 : ℝ)) R.filterPrimes atTop :=
  d.T.tendstoGtLam_3.comp R.tendstoFilterPrimes

theorem facBd : Tendsto d.σ R.filterPrimes atTop := by
  refine (d.tendstoGtLam_24.pos_mul_atTop d.valuePos_57 d.tendstoGtLam_3).congr' ?_
  filter_upwards [d.tendstoGtLam_3.eventually_gt_atTop 0] with p hp using div_mul_cancel₀ _ hp.ne'

theorem small (C : ℝ) : ∀ᶠ p in R.filterPrimes, (C * d.σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ) := by
  have subA : ∀ᶠ p in R.filterPrimes, (p.2 : ℕ) ∈ R.subA p.1 := R.filterPrimesIffPrime.2 (R.aMembershipEventuallyMem.mono fun _ h _ => h)
  filter_upwards [d.tendstoGtLam_24.eventually_le_const (lt_add_one _), subA, d.tendstoGtLam_3.eventually_ge_atTop 1,
    d.tendstoGtLam_3.eventually_ge_atTop (|C| * (d.s + 1)), R.tendstoFilterPrimes.eventually d.T.lamLePow_3,
    R.tendstoFilterPrimes.eventually (UFTopUnif.tendstoFilter.eventually_ge_atTop 1)] with p h₁ h₂ h₃ h₄ h₅ h₆
  have h0 : 0 ≤ d.σ p := Real.sqrt_nonneg _
  rw [div_le_iff₀ (by linarith)] at h₁
  have h₇ : |C * d.σ p| ≤ R.J p.1 := by
    rw [abs_mul, abs_of_nonneg h0]
    calc |C| * d.σ p ≤ |C| * (d.s + 1) * d.T.lam p.1 := by rw [mul_assoc]; gcongr
      _ ≤ d.T.lam p.1 * d.T.lam p.1 := by gcongr
      _ ≤ R.J p.1 := by rw [← sq]; exact h₅.1.trans h₅.2
  calc (C * d.σ p) ^ 3 ≤ R.J p.1 ^ 3 := (pow_le_pow_left₀ (abs_nonneg _) h₇ 3).trans' (by
        rw [← abs_pow]; exact le_abs_self _)
    _ ≤ R.J p.1 ^ 10 := pow_le_pow_right₀ h₆ (by norm_num)
    _ ≤ _ := (R.prLePow h₂ h₆).2.1

theorem ex : ∀ᶠ p in R.filterPrimes, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧ LocU fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1, d.facBd.eventually_gt_atTop 0] with p h₁ h₂ h₃
  rw [σ, Real.sq_sqrt (Real.sqrt_pos.1 h₃).le]
  exact ⟨h₁, h₂⟩

/-- 给出 prod5 的逐点定义。 -/
def prod5 : PadicFrobenius X R τ where
  𝔏 := d.T.SubGtCarrier
  val := d.val
  Tight := d.valPrimes
  ixA := d.ixA
  val_inv _ _ _ _ hy h := by simp only [val, d.depEqEq_2 hy fun β => .inl (h β)]
  corner := d.distBd6
  valuationPrimesMembership := d.valuationPrimesMembership
  hTightMembership_2 _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.idealInc _ _, (h.valuationPrimesEqZero (d.top hz) h').1⟩
  hTightMembership _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.idealInc2 _ _, (h.valuationPrimesEqZero (d.top hz) h').2.1⟩
  valuationPrimesEq := d.valuationPrimesEq
  finBd2 _ _ := d.finBd2
  addBd25 _ _ := d.addBd25
  valLeAdd2 _ _ _ := d.valLeAdd2
  valLeAdd _ _ _ := d.valLeAdd
  con _ _ _ := d.intSubr
  finLeSum u g _ ω γ U K hu hd hz hω _ _ := d.finLeSum u g ω γ U K hu hd hz hω
  W := d.T.A.res
  ζ := d.T.ζ
  σ := d.σ
  E := d.E
  ex := d.ex
  facBd := d.facBd
  small := d.small
  red _ _ hx hx' := by
    obtain ⟨V, hV, h⟩ := d.evalEq_145 hx
    obtain ⟨V', hV', h'⟩ := d.evalEq_145 hx'
    exact hV ▸ hV' ▸ h.tendstoGtRel h'

end Data

theorem dataProdEq {X : mat7} (h : ∀ R : UFTopUnif, 0 < R.n → Nonempty (FSF X R)) : TightCond X := by
  intro R τ hn hτ
  obtain ⟨S⟩ := h R hn
  have hτ' : ∀ l, 0 < τ l ∧ τ l < 2 := fun l => ⟨(hτ l).1, (hτ l).2.1⟩
  obtain ⟨Z, hZImpl⟩ := existsMatrixDep R hτ'
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow hZImpl.1 hZImpl.cardCompTendsto
  exact ⟨Data.prod5 ⟨S, hn, hτ', Z, hZImpl, E, hE⟩⟩

end APF.PPM
end
end

/- P.M24989 -/
section
noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Module

namespace NumFieldMvPolyCond_26

variable {F : Type} [Field F]

private theorem addBound_88 (w : InfinitePlace F) (a b : F) : w (a + b) ≤ w a + w b := by
  simpa only [InfinitePlace.coe_apply] using w.1.add_le a b

private theorem subLeMax (w : InfinitePlace F) (a b : F) : w (a - b) ≤ w a + w b := by
  have h := w.1.add_le a (-b)
  rw [AbsoluteValue.map_neg] at h
  simpa only [InfinitePlace.coe_apply, sub_eq_add_neg] using h

private theorem mulEq_450 (w : InfinitePlace F) (k : ℕ) (a : F) : w (k * a) = k * w a := by
  rw [map_mul, InfinitePlace.map_natCast]

private theorem addBound_314 (w : InfinitePlace F) (j : ℕ) (x y : F) : w (x + j * y) ≤
    w x + j * w y :=
  (addBound_88 w x _).trans_eq (by rw [mulEq_450])

def polynomialAux_47 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R :=
  ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 0)

theorem polynomialEqRangeCoeff {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (c : R) :
    (polynomialAux_47 G).eval c = rangeCoeff G c 1 := by
  simp [polynomialAux_47, rangeCoeff, MvPolynomial.eval_eq', Polynomial.eval_finsetSum, Fin.prod_univ_two]

theorem finsuppEqAdd_5 (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem addEqQ_4 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q)
    {m : Fin 2 →₀ ℕ} (hm : G.coeff m ≠ 0) : m 0 + m 1 = q := by
  rw [← finsuppEqAdd_5]
  by_contra h
  exact hm (hG.coeff_eq_zero h)

theorem polynomialLeQ {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : (polynomialAux_47 G).natDegree ≤ q := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have h := addEqQ_4 hG (MvPolynomial.mem_support_iff.mp hm)
  omega

theorem polynomialEqSupport_3 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (k : ℕ) :
    (polynomialAux_47 G).coeff k = ∑ m ∈ G.support, if k = m 0 then G.coeff m else 0 := by
  simp [polynomialAux_47]

/-- 利用外延性证明 polynomialAux_47 G 非零。 -/
theorem polynomialNeZero_6 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (h0 : G ≠ 0) : polynomialAux_47 G ≠ 0 := by
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.ne_zero_iff.mp h0
  intro hP
  have hc := congrArg (fun P => AddMonoidAlgebra.coeff P (m₀ 0)) hP
  simp only [polynomialEqSupport_3, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single m₀] at hc
  · simp only [↓reduceIte] at hc
    exact hm₀ hc
  · intro m hm hNeA
    rw [ite_eq_right_iff]
    intro heq
    have h1 := addEqQ_4 hG (MvPolynomial.mem_support_iff.mp hm)
    have h2 := addEqQ_4 hG hm₀
    refine absurd ?_ hNeA
    ext i
    fin_cases i
    · exact heq.symm
    · simp only [Fin.mk_one]
      omega
  · intro hm
    exact absurd (MvPolynomial.mem_support_iff.mpr hm₀) hm

open Classical in
theorem sumEqCard_5 [NumberField F] {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
    (hG : G.IsHomogeneous q) (h0 : G ≠ 0)
    (s : Finset ℕ) : (s.filter fun j : ℕ => rangeCoeff G (-(j : 𝓞 F)) 1 = 0).card ≤ q := by
  classical
  have hP := polynomialNeZero_6 hG h0
  calc _ ≤ (polynomialAux_47 G).roots.toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun j : ℕ => -(j : 𝓞 F)) ?_ ?_
        · intro j hj
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
          simp [Polynomial.mem_roots hP, polynomialEqRangeCoeff, hj.2]
        · intro a _ b _ hab
          simpa using hab
    _ ≤ (polynomialAux_47 G).roots.card := Multiset.toFinset_card_le _
    _ ≤ (polynomialAux_47 G).natDegree := Polynomial.card_roots' _
    _ ≤ q := polynomialLeQ hG

theorem cardLeFinrank_5 [NumberField F] : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  rw [← InfinitePlace.sum_mult_eq, Fintype.card_eq_sum_ones]
  exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos

/-- 用多项式估计证明条件 False。 -/
theorem castSubMulEq (w : InfinitePlace F) (x y : F) {n j j' : ℕ} (hj' : j' < n + 1) (hlt : j < j')
    (h : 2 * (n + 1) * w (x + j * y) < max (w x) (w y))
    (h' : 2 * (n + 1) * w (x + j' * y) < max (w x) (w y)) : False := by
  have hy : w y ≤ w (x + j' * y) + w (x + j * y) := by
    have e : (((j' - j : ℕ) : F)) * y = (x + j' * y) - (x + j * y) := by
      push_cast [Nat.cast_sub hlt.le]
      ring
    have h1 := subLeMax w (x + j' * y) (x + j * y)
    rw [← e, mulEq_450] at h1
    have h2 : (1 : ℝ) ≤ ((j' - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j' - j)
    nlinarith [apply_nonneg w y]
  have hx : w x ≤ w (x + j * y) + j * w y := by
    have h1 := subLeMax w (x + j * y) (j * y)
    rwa [add_sub_cancel_right, mulEq_450] at h1
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
  have hA := apply_nonneg w (x + j * y)
  have hB := apply_nonneg w (x + j' * y)
  have hM : max (w x) (w y) ≤ (n + 1) * (w (x + j * y) + w (x + j' * y)) := by
    refine max_le ?_ ?_
    · nlinarith [apply_nonneg w y]
    · nlinarith
  nlinarith

theorem rangeLeOne_2 (w : InfinitePlace F) (x y : F) (n : ℕ) :
    ((Finset.range (n + 1)).filter fun j : ℕ =>
        2 * (n + 1) * w (x + j * y) < max (w x) (w y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_range] at ha hb
  by_contra hNeA
  rcases lt_or_gt_of_ne hNeA with hab | hab
  · exact castSubMulEq w x y hb.1 hab ha.2 hb.2
  · exact castSubMulEq w x y ha.1 hab hb.2 ha.2

theorem logBound_277 {H M A c : ℝ} (hM0Aux : 0 ≤ M) (hA : M = 0 → A = 0) (hMc : M ≤ c * A) (hc : 1 ≤ c)
    (hH : H ≤ Real.log M) : H - Real.log c ≤ Real.log A := by
  rcases eq_or_lt_of_le hM0Aux with h0 | hpos
  · rw [hA h0.symm, Real.log_zero]
    rw [← h0, Real.log_zero] at hH
    linarith [Real.log_nonneg hc]
  · have hToRealEqENNReal : 0 < A := by
      by_contra hle
      nlinarith
    have := Real.log_le_log hpos hMc
    rw [Real.log_mul (by positivity) hToRealEqENNReal.ne'] at this
    linarith

end NumFieldMvPolyCond_26

open NumFieldMvPolyCond_26 in
/-- 由双向不等式得到条件 NumFieldMvPolyCond_26。 -/
theorem finrankSmall : NumFieldMvPolyCond_26 := by
  intro F _ _ q G hG0Aux hG x y H hH
  classical
  let n := finrank ℚ F + q
  let small : InfinitePlace F → Finset ℕ := fun w =>
    (Finset.range (n + 1)).filter fun j : ℕ =>
        2 * (n + 1) * w ((x : F) + j * y) < max (w (x : F)) (w (y : F))
  let zeros : Finset ℕ := (Finset.range (n + 1)).filter fun j : ℕ => rangeCoeff G (-(j : 𝓞 F)) 1 = 0
  have hcard : (zeros ∪ Finset.univ.biUnion small).card < (Finset.range (n + 1)).card := by
    rw [Finset.card_range]
    have h1 : (Finset.univ.biUnion small).card ≤ finrank ℚ F :=
      (Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun w _ => rangeLeOne_2 w _ _ n).trans
        (by simpa using cardLeFinrank_5 (F := F)))
    have h2 : zeros.card ≤ q := sumEqCard_5 hG hG0Aux _
    have := Finset.card_union_le zeros (Finset.univ.biUnion small)
    omega
  obtain ⟨j, hj, hExistsMemNotMemOfCardLtCardHcard⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or,
      not_exists] at hExistsMemNotMemOfCardLtCardHcard
  have hjn : j < n + 1 := Finset.mem_range.mp hj
  refine ⟨j, by omega, fun hz => hExistsMemNotMemOfCardLtCardHcard.1 (Finset.mem_filter.mpr ⟨hj, hz⟩), fun w => ?_⟩
  have hw : ¬ 2 * (n + 1) * w ((x : F) + j * y) < max (w (x : F)) (w (y : F)) :=
    fun hlt => hExistsMemNotMemOfCardLtCardHcard.2 w (Finset.mem_filter.mpr ⟨hj, hlt⟩)
  have hcast : ((n : ℕ) : ℝ) + 1 = (finrank ℚ F : ℝ) + q + 1 := by push_cast [n]; ring
  refine logBound_277 (le_max_of_le_left (apply_nonneg w _)) (fun h0 => ?_) ?_ ?_ (hH w)
  · have hx : w (x : F) = 0 := le_antisymm (h0 ▸ le_max_left _ _) (apply_nonneg w _)
    have hy : w (y : F) = 0 := le_antisymm (h0 ▸ le_max_right _ _) (apply_nonneg w _)
    have := addBound_314 w j x y
    rw [hx, hy, mul_zero, add_zero] at this
    exact le_antisymm this (apply_nonneg w _)
  · rw [← hcast]
    exact not_lt.mp hw
  · rw [← hcast]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

end Arithmetic.BinaryForms

end

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Arithmetic.modularCard

variable {F : Type} [Field F] [NumberField F]

private theorem houseEqZero_2 : house (((0 : 𝓞 F)) : F) = 0 := by
  have h := house_intCast (K := F) 0
  simp only [Int.cast_zero, abs_zero] at h
  simpa using h

private def supportHouse (P : MvPolynomial (Fin 2) (𝓞 F)) : ℝ :=
  ∑ m ∈ P.support, house ((P.coeff m : 𝓞 F) : F)

private theorem supportHouseNonneg (P : MvPolynomial (Fin 2) (𝓞 F)) : 0 ≤ supportHouse P :=
  Finset.sum_nonneg fun _ _ => house_nonneg _

private theorem supportHouseEqHouse_4 (P : MvPolynomial (Fin 2) (𝓞 F)) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : P.support ⊆ s) : supportHouse P = ∑ m ∈ s, house ((P.coeff m : 𝓞 F) : F) := by
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]
  exact houseEqZero_2

private theorem houseLeSupportHouse (P : MvPolynomial (Fin 2) (𝓞 F)) (m : Fin 2 →₀ ℕ) :
    house ((P.coeff m : 𝓞 F) : F) ≤ supportHouse P := by
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (f := fun m => house ((P.coeff m : 𝓞 F) : F))
      (fun _ _ => house_nonneg _) hm
  · rw [notMem_support_iff.mp hm, houseEqZero_2]
    exact supportHouseNonneg P

private theorem supportHouseBound_2 (P Q : MvPolynomial (Fin 2) (𝓞 F)) :
    supportHouse (P + Q) ≤ supportHouse P + supportHouse Q := by
  classical
  rw [supportHouseEqHouse_4 (P + Q) (support_add (p := P) (q := Q)),
    supportHouseEqHouse_4 P Finset.subset_union_left,
        supportHouseEqHouse_4 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m from rfl]
  push_cast
  exact house_add_le _ _

private theorem supportHouseBound_3 {ι : Type} (s : Finset ι) (P : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    supportHouse (∑ i ∈ s, P i) ≤ ∑ i ∈ s, supportHouse (P i) :=
  Finset.le_sum_of_subadditive supportHouse (by simp [supportHouse]) supportHouseBound_2 s P

private theorem supportHouseLeHouse_4 (d : Fin 2 →₀ ℕ) (c : 𝓞 F) :
    supportHouse (monomial d c) ≤ house ((c : 𝓞 F) : F) := by
  classical
  rw [supportHouseEqHouse_4 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem supportHouseBound (P Q : MvPolynomial (Fin 2) (𝓞 F)) :
    supportHouse (P * Q) ≤ supportHouse P * supportHouse Q := by
  classical
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [as_sum P, as_sum Q]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have e : supportHouse P * supportHouse Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      house ((P.coeff a : 𝓞 F) : F) * house ((Q.coeff b : 𝓞 F) : F) := by
    unfold supportHouse
    exact Finset.sum_mul_sum _ _ _ _
  rw [h, e]
  refine (supportHouseBound_3 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (supportHouseBound_3 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (supportHouseLeHouse_4 _ _).trans ?_
  push_cast
  exact house_mul_le _ _

private theorem supportHouseLeOne : supportHouse (1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  refine (supportHouseLeHouse_4 0 1).trans ?_
  have h : (((1 : 𝓞 F) : F)) = ((1 : ℤ) : F) := by push_cast; rfl
  rw [h, house_intCast]
  simp

private theorem supportHouseLeMax (P : MvPolynomial (Fin 2) (𝓞 F)) (n : ℕ) :
    supportHouse (P ^ n) ≤ supportHouse P ^ n := by
  induction n with
  | zero => simpa using supportHouseLeOne
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (supportHouseBound _ _).trans
      (mul_le_mul_of_nonneg_right ih (supportHouseNonneg P))

private theorem houseEq_5 (n : ℤ) : house ((n : 𝓞 F) : F) = |(n : ℝ)| := by
  have h : ((n : 𝓞 F) : F) = ((n : ℤ) : F) := by simp
  rw [h, house_intCast]
  push_cast
  rfl

private theorem supportHouseLeOne_5 : supportHouse (X 1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  refine (supportHouseLeHouse_4 _ 1).trans ?_
  have := houseEq_5 (F := F) 1
  push_cast at this
  simp [this]

private theorem supportHouseLeAdd_5 (j : ℕ) :
    supportHouse (X 0 - C (j : 𝓞 F) * X 1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ j + 1 := by
  have h : (X 0 - C (j : 𝓞 F) * X 1 : MvPolynomial (Fin 2) (𝓞 F)) =
      monomial (Finsupp.single 0 1) ((1 : ℤ) : 𝓞 F) + monomial (Finsupp.single 1 1)
          ((-(j : ℤ) : ℤ) : 𝓞 F) := by
    rw [sub_eq_add_neg, C_mul_X_eq_monomial, ← map_neg]
    push_cast
    rfl
  rw [h]
  refine (supportHouseBound_2 _ _).trans ?_
  refine (add_le_add (supportHouseLeHouse_4 _ _) (supportHouseLeHouse_4 _ _)).trans ?_
  rw [houseEq_5, houseEq_5]
  push_cast
  rw [abs_neg, Nat.abs_cast]
  simp [add_comm]

omit [NumberField F] in
private theorem rangeEq_40 (j : 𝓞 F) (G : MvPolynomial (Fin 2) (𝓞 F)) :
    mvPDvdEval j G = ∑ d ∈ G.support, C (G.coeff d) * ((X 0 - C j * X 1) ^ d 0 * X 1 ^ d 1) := by
  rw [mvPDvdEval, aeval_def, eval₂_eq']
  simp [Fin.prod_univ_two, algebraMap_eq]

omit [NumberField F] in
private theorem addEqQ {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
    (hG : G.IsHomogeneous q)
    {d : Fin 2 →₀ ℕ} (hd : d ∈ G.support) : d 0 + d 1 = q := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG (mem_support_iff.mp hd)

omit [NumberField F] in
private theorem supportLeTotalDegree {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} (hG : G.IsHomogeneous q) :
    G.support.card ≤ q + 1 := by
  calc G.support.card ≤ (Finset.range (q + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun d => d 0) (fun d hd => ?_)
            (fun d hd e he hde => ?_)
        · have := addEqQ hG hd
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · have h1 := addEqQ hG hd
          have h2 := addEqQ hG he
          simp only at hde
          ext i
          fin_cases i
          · exact hde
          · simp only [Fin.mk_one, Fin.isValue]
            omega
    _ = q + 1 := Finset.card_range _

private theorem houseLeExp_2 (c : 𝓞 F) {B : ℝ} (h : varLocalHeight c ≤ B) : house ((c : 𝓞 F) : F) ≤
    Real.exp B := by
  have e : max 1 (house ((c : 𝓞 F) : F)) = Real.exp (varLocalHeight c) := by
    unfold varLocalHeight
    rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  calc house ((c : 𝓞 F) : F) ≤ max 1 (house ((c : 𝓞 F) : F)) := le_max_right _ _
    _ = Real.exp (varLocalHeight c) := e
    _ ≤ Real.exp B := Real.exp_le_exp.mpr h

/-- 给出 supportHouse (mvPDvdEval (j : 𝓞 F) G) 的上界。 -/
private theorem houseLeSupportHouse_3 {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} (j : ℕ)
    (hG : G.IsHomogeneous q) (hc : ∀ i, varLocalHeight (G.coeff i) ≤ B) :
    supportHouse (mvPDvdEval (j : 𝓞 F) G) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) := by
  rw [rangeEq_40]
  refine (supportHouseBound_3 _ _).trans ?_
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have htermA : ∀ d ∈ G.support, supportHouse
      (C (G.coeff d) * ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1)) ≤
      Real.exp B * ((j : ℝ) + 1) ^ q := by
    intro d hd
    have hq : d 0 ≤ q := by have := addEqQ hG hd; omega
    calc _ ≤ supportHouse (C (G.coeff d)) * supportHouse ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1) :=
          supportHouseBound _ _
      _ ≤ Real.exp B * (((j : ℝ) + 1) ^ d 0 * 1) := by
          apply mul_le_mul ?_ ?_ (supportHouseNonneg _) (Real.exp_pos _).le
          · rw [C_apply]
            exact (supportHouseLeHouse_4 0 _).trans (houseLeExp_2 _ (hc d))
          · refine (supportHouseBound _ _).trans
                (mul_le_mul ?_ ?_ (supportHouseNonneg _) (by positivity))
            · exact (supportHouseLeMax _ _).trans
                  (pow_le_pow_left₀ (supportHouseNonneg _) (supportHouseLeAdd_5 j) _)
            · exact (supportHouseLeMax _ _).trans (pow_le_one₀ (supportHouseNonneg _) supportHouseLeOne_5)
      _ ≤ Real.exp B * ((j : ℝ) + 1) ^ q := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj hq) (Real.exp_pos _).le
  calc ∑ d ∈ G.support, supportHouse (C (G.coeff d) * ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1))
        ≤ ∑ _d ∈ G.support, Real.exp B * ((j : ℝ) + 1) ^ q := Finset.sum_le_sum htermA
    _ = G.support.card * (Real.exp B * ((j : ℝ) + 1) ^ q) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast supportLeTotalDegree hG) (by positivity)

/-- 逐步推得条件 NumFieldMvPolyCond_27。 -/
theorem castNonnegCoeffNorm : NumFieldMvPolyCond_27 := by
  intro F _ _ q G B j hG hB hc i
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hq : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have cofNorm : (1 : ℝ) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
    one_le_mul_of_one_le_of_one_le hq (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB)
        (one_le_pow₀ hj))
  have logMax_18 : house ((((mvPDvdEval (j : 𝓞 F) G).coeff i : 𝓞 F)) : F) ≤
      (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
    (houseLeSupportHouse _ _).trans (houseLeSupportHouse_3 j hG hc)
  have diffExp : varLocalHeight ((mvPDvdEval (j : 𝓞 F) G).coeff i) ≤
      Real.log ((q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q)) := by
    unfold varLocalHeight
    exact Real.log_le_log (by positivity) (max_le cofNorm logMax_18)
  have e : Real.log ((q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q)) =
      Real.log ((q : ℝ) + 1) + (B + q * Real.log ((j : ℝ) + 1)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_exp,
      Real.log_pow]
  have h2 : Real.log ((j : ℝ) + 1) ≤ Real.log (2 * ((j : ℝ) + 1)) :=
      Real.log_le_log (by positivity) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  linarith

end Arithmetic.BinaryForms

end
end

/- P.M10020 -/
section
noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial

namespace MvPolyIsHomogCond_17

variable {R : Type} [CommRing R]

lemma polynomialEq_22 (j : R) : mvPDvdEval j (X 0) = X 0 - C j * X 1 := by
  simp [mvPDvdEval]

lemma algebraMapEqEq (j : R) : mvPDvdEval j (X 1) = X 1 := by
  simp [mvPDvdEval]

lemma polynomialEq_15 (j a : R) : mvPDvdEval j (C a) = C a := by
  simp [mvPDvdEval, algebraMap_eq]

lemma addEq_500 (j : R) (p q : MvPolynomial (Fin 2) R) : mvPDvdEval j (p + q) =
    mvPDvdEval j p + mvPDvdEval j q := by
  simp [mvPDvdEval]

lemma mulEq_251 (j : R) (p q : MvPolynomial (Fin 2) R) : mvPDvdEval j (p * q) =
    mvPDvdEval j p * mvPDvdEval j q := by
  simp [mvPDvdEval]

lemma mvPolyEq_23 (v : Fin 2 → R) (g : Fin 2 → MvPolynomial (Fin 2) R) (φ : MvPolynomial (Fin 2) R) :
    eval v (aeval g φ) = eval (fun i => eval v (g i)) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

lemma rangeCoeffEq_13 (j : R) (G : MvPolynomial (Fin 2) R) (x y : R) :
    rangeCoeff (mvPDvdEval j G) (x + j * y) y = rangeCoeff G x y := by
  unfold rangeCoeff mvPDvdEval
  rw [mvPolyEq_23]
  congr 2
  funext i
  fin_cases i <;> simp

lemma rangeCoeffEq_12 (j : R) (G : MvPolynomial (Fin 2) R) :
    rangeCoeff (mvPDvdEval j G) 0 1 = rangeCoeff G (-j) 1 := by
  have h := rangeCoeffEq_13 j G (-j) 1
  simpa using h

lemma mvPolyIsHomog_11 (j : R) (G : MvPolynomial (Fin 2) R) (q : ℕ) (hG : G.IsHomogeneous q) :
    (mvPDvdEval j G).IsHomogeneous q := by
  have h := hG.aeval (![X 0 - C j * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) R) (n := 1)
      (fun i => by
    fin_cases i
    · simpa using (isHomogeneous_X R 0).sub ((isHomogeneous_C_mul_X j 1))
    · simpa using isHomogeneous_X R 1)
  rw [one_mul] at h
  unfold mvPDvdEval
  exact h

lemma mvPolyInductionOnEq_2 {S : Type} [CommRing S] (f : R →+* S) (j : R) (G : MvPolynomial (Fin 2) R) :
    map f (mvPDvdEval j G) = mvPDvdEval (f j) (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [polynomialEq_15]
  | add p q hp hq => simp [addEq_500, hp, hq]
  | mul_X p n hp =>
    rw [mulEq_251, map_mul, hp, map_mul, mulEq_251, map_X]
    fin_cases n <;> simp [polynomialEq_22, algebraMapEqEq]

lemma polynomialEqAlgebraMapEqEq (j : R) : mvPDvdEval (-j) (mvPDvdEval j (X 0)) = X 0 := by
  rw [polynomialEq_22]
  simp [mvPDvdEval, algebraMap_eq]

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

end MvPolyIsHomogCond_17

open MvPolyIsHomogCond_17 in
theorem arithmeticAux_47 : Arithmetic.BinaryForms.MvPolyIsHomogCond_17 := by
  intro R _ j G
  exact ⟨mvPolyIsHomog_11 j G, rangeCoeffEq_13 j G, rangeCoeffEq_12 j G,
    fun S _ f => mvPolyInductionOnEq_2 f j G, gEq_15 j G⟩

end Arithmetic.BinaryForms

end

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Module Arithmetic.modularCard Arithmetic.F
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)

def NumFieldMvPolyCond_108 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (B' : ℝ),
  1 ≤ q → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → rangeCoeff G 0 1 ≠ 0 →
      0 ≤ B' →
    (∀ i, varLocalHeight (G.coeff i) ≤ B') →
    ∃ (wittVectorSubfield_16 : 𝓞 F) (u w : Polynomial (𝓞 F)), wittVectorSubfield_16 ≠ 0 ∧
      u * polynomialAux_7 G + w * Polynomial.derivative (polynomialAux_7 G) = Polynomial.C wittVectorSubfield_16 ∧
      varLocalHeight wittVectorSubfield_16 ≤ 8 * q ^ 2 * (B' + 1)

def ArithCondCond_30 : Prop := MvPolyIsHomogCond_21 → CharZeroMvPolyCond_23 → NumFieldPolyCond_4 → NumFieldMvPolyCond_108

end Arithmetic.BinaryForms

end

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Module Arithmetic.modularCard Arithmetic.F

namespace NumFieldMvPolyCond_36

/-- 求出 rangeCoeff G 0 1 的等价表达式。 -/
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

end NumFieldMvPolyCond_36

end Arithmetic.BinaryForms

end

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial

namespace ArithCond_184

theorem mulEq_251 {R : Type} [CommRing R] (j : R) (a b : MvPolynomial (Fin 2) R) :
    mvPDvdEval j (a * b) = mvPDvdEval j a * mvPDvdEval j b := by
  unfold mvPDvdEval
  exact map_mul _ a b

theorem unfoldMapDvdDvd {R : Type} [CommRing R] (j : R) {a b : MvPolynomial (Fin 2) R} (h : a ∣ b) :
    mvPDvdEval j a ∣ mvPDvdEval j b := by
  unfold mvPDvdEval
  exact map_dvd _ h

theorem isUnitAux_60 {R : Type} [CommRing R] (j : R) {a : MvPolynomial (Fin 2) R} (h : IsUnit a) :
    IsUnit (mvPDvdEval j a) := by
  unfold mvPDvdEval
  exact h.map _

end ArithCond_184

open ArithCond_184 in
/-- 改写后证明条件 ArithCond_184。 -/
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

end Arithmetic.BinaryForms

end

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial

namespace MvPolyIsHomogCond_21

theorem supportEq_12 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) :
    polynomialAux_7 G = ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 1) := by
  rw [polynomialAux_7, aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

theorem coeffEqSupport_12 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (i : ℕ) :
    (polynomialAux_7 G).coeff i = ∑ m ∈ G.support, if m 1 = i then G.coeff m else 0 := by
  rw [supportEq_12, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h₁ h₂ h₂ <;> first | rfl | (exfalso; omega)

theorem mEqFinsupp {q : ℕ} (m : Fin 2 →₀ ℕ) (h : m 0 + m 1 = q) :
    m = Finsupp.single 0 (q - m 1) + Finsupp.single 1 (m 1) := by
  ext j
  fin_cases j
  · simp; omega
  · simp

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

end MvPolyIsHomogCond_21

open MvPolyIsHomogCond_21 in
/-- 分情况证明条件 MvPolyIsHomogCond_21。 -/
theorem polynomialEqSupport : MvPolyIsHomogCond_21 := by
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

end Arithmetic.BinaryForms

end

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial

private lemma aevalEqPoly_9 {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    aeval ![Polynomial.X, 1] (rename (Equiv.swap (0 : Fin 2) 1) G) = polynomialAux_7 G := by
  rw [polynomialAux_7, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp

private lemma renameEqG_2 {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) G) = G := by
  rw [rename_rename]
  have hidAux : ⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = id := by
    funext i
    simp
  rw [hidAux, rename_id_apply]

private lemma polynomialEqRename_2 {K : Type} [Field K] {q : ℕ} {G : MvPolynomial (Fin 2) K}
    (hG : G.IsHomogeneous q) :
    (polynomialAux_7 G).homogenize q = rename (Equiv.swap (0 : Fin 2) 1) G :=
  Polynomial.homogenize_eq_of_isHomogeneous (hG.rename_isHomogeneous) (aevalEqPoly_9 G)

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

/-- 逐点验证条件 CharZeroMvPolyCond_23。 -/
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

end Arithmetic.BinaryForms

end

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Arithmetic.modularCard Arithmetic.F

namespace ArithCondCond_30

theorem rangeCoeffEq_5 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : rangeCoeff (map f G) 0 1 = f (rangeCoeff G 0 1) := by
  have h : (f ∘ ![(0 : R), 1]) = ![0, 1] := by funext i; fin_cases i <;> simp
  rw [rangeCoeff, rangeCoeff, eval_map, eval, coe_eval₂Hom, eval₂_comp_left, h, RingHom.comp_id]

theorem valueEqZero_189 {F : Type} [Field F] [NumberField F] : varLocalHeight (0 : 𝓞 F) = 0 := by
  simp [varLocalHeight, house]

end ArithCondCond_30

open ArithCondCond_30 in
/-- 分情况证明条件 ArithCondCond_30。 -/
theorem hBHcoef : ArithCondCond_30 := by
  intro hAC hASImpl hRD F _ _ q G B' hq hG hsq h01Aux hB' hcoefA
  obtain ⟨hHB, hPoint_4⟩ := hAC (𝓞 F) q G hG
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have hMapDivEq : rangeCoeff (map (algebraMap (𝓞 F) F) G) 0 1 ≠ 0 := by
    rw [rangeCoeffEq_5]
    exact fun h => h01Aux (hinj (h.trans (map_zero _).symm))
  obtain ⟨hdegAux, hsep⟩ := hASImpl F q _ (hG.map _) hsq hMapDivEq
  rw [hPoint_4] at hdegAux hsep
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at hdegAux
  refine hRD F q (polynomialAux_7 G) B' hq hdegAux hsep hB' fun i => ?_
  rw [hHB i]
  split_ifs
  · exact hcoefA _
  · rw [valueEqZero_189]; exact hB'

end Arithmetic.BinaryForms

end

noncomputable section
namespace Arithmetic.BinaryForms
open NumberField Module Arithmetic.modularCard Arithmetic.F

namespace ArithCond_86

variable {F : Type} [Field F] [NumberField F]

theorem infinitePlaceEqLog (y : 𝓞 F) (hy : y ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F)) = logNorm y := by
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have h1 := InfinitePlace.prod_eq_abs_norm (y : F)
  have h2 : ((Algebra.norm ℤ y : ℤ) : ℚ) = Algebra.norm ℚ (y : F) := Algebra.coe_norm_int y
  rw [← h2] at h1
  push_cast at h1
  unfold logNorm
  rw [← h1, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hy').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

omit [NumberField F] in
theorem logEq_144 (w : InfinitePlace F) (x y : F) (hy : y ≠ 0) :
    Real.log (w y) + Real.log (max 1 (w (x / y))) = Real.log (max (w x) (w y)) := by
  have hwy : 0 < w y := InfinitePlace.pos_iff.2 hy
  rw [← Real.log_mul hwy.ne' (lt_of_lt_of_le one_pos (le_max_left _ _)).ne', map_div₀,
    mul_max_of_nonneg _ _ hwy.le, mul_one, mul_div_cancel₀ _ hwy.ne', max_comm]

end ArithCond_86

open ArithCond_86 in
theorem hySumAddDistrib : ArithCond_86 := by
  intro hunitAux_7 F _ _ x y hy
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  rw [hunitAux_7 F x y hy, ← infinitePlaceEqLog y hy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mul_add, logEq_144 w _ _ hy']

end Arithmetic.BinaryForms

end
end

/- P.M40786 -/
section
section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.Reg
open APF APF.ResGeo APF.PPM RMA

section CoeffH
variable [K : srA] {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}

theorem monotoneLift {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in subIff2,
    (Arithmetic.Reg.erA s) a ≤ (Arithmetic.Reg.erA s) a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [antitoneBd, lamBd2] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

theorem SubIffFamCond_3.mono {j a a' c c' : ℕ} (h : SubIffFamCond_3 d n C₀ j a c) (ha : a' ≤ a)
    (hc : c ≤ c') :
    SubIffFamCond_3 d n C₀ j a' c' := by
  filter_upwards [h, monotoneLift ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem SubIffFam4.mono {C₁ : ℝ} {j a c c' : ℕ} (h : SubIffFam4 d n C₀ C₁ j a c) (hc : c ≤ c') :
    SubIffFam4 d n C₀ C₁ j a c' := by
  filter_upwards [h, monotoneLift (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

variable [Bd (n : ℝ)] [Bd (C₀ : ℝ)] [Bd C]

end CoeffH

end Arithmetic.Reg
end
end
end

/- P.M73812 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.LeIffPrimes
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA

end Arithmetic.E.LeIffPrimes
end
end

/- P.M98521 -/
section
section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExpThry
open APF APF.ResGeo APF.PPM
open Arithmetic.Reg (srA sumEv srMem erA val5 iffIffSr xLeSr)
open Arithmetic.E.DnsEstimates (Coeff2)

namespace ArithCond_72

theorem depthLeMin {J t : ℝ} {n k : ℕ} (hJA : 1 ≤ J) (hk : k ≤ n)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
    5 * (2 * Real.log J + 4) ^ k ≤ √t :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [Real.log_nonneg hJA]) hk)
      (by norm_num)).trans h

theorem tBd3 {t : ℝ} (ht : 1 ≤ t) : √t ≤ t := by
  have h1 : 1 ≤ √t := Real.one_le_sqrt.2 ht
  nlinarith [Real.mul_self_sqrt (show 0 ≤ t by linarith)]

theorem numNonneg {t X : ℝ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) : (5 * X - 4) * ar22 t ≤ t⁻¹ ^ 5 := by
  have hs : 0 < √t := Real.sqrt_pos.2 (by linarith)
  have e : (5 * X - 4) * ar22 t = (5 * X - 4) / √t * t⁻¹ ^ 5 := by unfold ar22; ring
  rw [e]
  exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith) hs.le)

theorem exceptionalLeHt {t X l : ℝ} {b : ℕ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) (hl : 0 ≤ l) (hl' : l ≤ t ^ b)
    (hb : 1 ≤ b) : (2 * X - 1) * l ^ 256 ≤ t ^ (b * 530) := by
  have h1 : 2 * X - 1 ≤ t := by linarith [tBd3 ht]
  calc (2 * X - 1) * l ^ 256 ≤ t * (t ^ b) ^ 256 :=
        mul_le_mul h1 (pow_le_pow_left₀ hl hl' 256) (by positivity) (by linarith)
    _ = t ^ (b * 256 + 1) := by rw [← pow_mul, pow_succ]; ring
    _ ≤ t ^ (b * 530) := pow_le_pow_right₀ ht (by omega)

end ArithCond_72

open ArithCond_72 in
/-- 利用单调性证明关于积的断言。 -/
theorem resPrimes (sizes : SrAr9) {A : AGG} (d : ArakDeg A) (h : d.NumMap 2000)
    (n : ℕ) (J t : ℝ)
    {Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), ExpSr (p := p) (A.res p) n η Λ → Prop}
    (matNeZero : ∀ (p : Nat.Primes) (η : ℝ) (Λ : Finset ℝ), 0 < η → η < 1 / 4 →
        (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ (p : ℕ)) →
      (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l') → 7 ≤ (p : ℕ) →
      ∃ 𝒥 : ExpSr (p := p) (A.res p) n η Λ, (𝒥.SmMod2 ∧ Q p n η Λ 𝒥) ∧ ∀ l : Λ, ∃ S :
          DenseD (p := p) (A.res p) n l η,
        DnsEstimates.Coeff2 S ∧ ∀ (j : Fin n) E, LocU E →
          𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
              S.evalEqZero2 (S.T.G (j + 1) E))
    (hn : 0 < n) (hT : 10 ^ 6 * ((max18 2000 n : ℝ) + 1) ^ 3 ≤ t) (hJA : t ^ (max5 n * 530) ≤ J)
    (hDepPos_3 : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
        Reg.resLog d Q n 10 2 (max5 n) (max5 n * 530) J t := by
  have hb : 1 ≤ max5 n ∧ (12 * 6 + 12) * (n + 1) + 9 ≤ max5 n - 1 ∧
      max18 2000 n + 4 ≤ max5 n - 1 ∧ 10 * ((n + 4) * 10 + 21) ≤ max5 n * 530 := by
    unfold max5 max18 ExpBd.max18; omega
  have m₁ : n ≤ max18 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ max18 2000 n := le_max_right _ _
  have m₃ : 10 ≤ max18 2000 n := le_trans (le_max_right n 10) (le_max_left _ _)
  let K : srA := ⟨max18 2000 n, max5 n - 1, 530, t, hb.2.2.1, le_rfl⟩
  have : Reg.Bd (n : ℝ) := ⟨Nat.cast_le.2 m₁⟩
  have : Reg.Bd ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 m₃⟩
  have : Reg.Bd (2000 : ℝ) := ⟨by exact_mod_cast m₂⟩
  have all := iffIffSr.1 ((Arithmetic.Reg.mulLePow2 n (C₀ := 10) (by omega)).and
      (Arithmetic.Reg.lamBd2.and
    (Arithmetic.Reg.lamBd 2 1 (xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)))))
  have idealLeOne : (7 : ℝ) ≤ t := (xLeSr (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have hPowLeJ_7 : (7 : ℝ) ≤ J :=
    idealLeOne.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans hJA)
  have diffExp : Real.log J ≤ t := by
    have := depthLeMin (k := 1) (by linarith) hn hDepPos_3
    linarith [tBd3 (show 1 ≤ t by linarith), Real.log_nonneg (show 1 ≤ J by linarith)]
  have ok : ∀ l : ℝ, t ^ max5 n / 2 ≤ l → l ≤ t ^ max5 n → srA.SrLam ⟨J, l⟩ :=
      fun l hl hl' => by
    have hpowA : t ^ (max5 n - 1) ≤ l :=
      calc t ^ (max5 n - 1) = t ^ (max5 n - 1) * 2 / 2 := by ring
        _ ≤ t ^ (max5 n - 1) * t / 2 := by gcongr; linarith
        _ = t ^ max5 n / 2 := by rw [← pow_succ, Nat.sub_add_cancel hb.1]
        _ ≤ l := hl
    refine ⟨hT, hpowA, ?_, diffExp⟩
    calc l ^ 530 ≤ (t ^ max5 n) ^ 530 :=
          pow_le_pow_left₀ (le_trans (by positivity) hpowA) hl' 530
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  have e_t : ∀ s : Sc, sumEv s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have existsCongr : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    matNeZero p _ Λ hη existsCongr (fun l hl => by
      obtain ⟨-, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hPowLeJ_7.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' htLeRk => ?_⟩
  have hok := ok l (hΛ l l.2).1 (hΛ l l.2).2
  obtain ⟨⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.logSubIff ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (max5 n * 530 : ℕ) := by
      exact_mod_cast hb.2.2.2
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  have hj : (j : ℕ) + 1 ≤ n := j.2
  have hdj := depthLeMin (k := (j : ℕ) + 1) (by linarith) hj hDepPos_3
  have adm : DnsEstimates.NatAbsMin n 6 (⟨J, l⟩ : Sc) := ⟨hn, by norm_num, hb.2.1, hok⟩
  obtain ⟨y, hy, hl⟩ := sizes (_K := K) (d := d) (C := 2000) (s := ⟨J, l⟩)
      (fun p => S p.1 p.2.1 p.2.2 l) h adm
    (fun p => hL p.1 p.2.1 p.2.2 l) hDepPos_3 ((j : ℕ) + 1) hj z hz₀ hz' L htLeRk
  have hErrBd := numNonneg (show 1 ≤ t by linarith) hdj
  obtain ⟨suppLeLog, hUnivGtGood, hgood⟩ := hl.mono (ratMono_2 := erA ⟨J, l⟩ 5) (e' := erA ⟨J, l⟩ 5) hErrBd hErrBd
  refine ⟨y, suppLeLog, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, hUnivGtGood, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 := exceptionalLeHt (b := max5 n) (show 1 ≤ t by linarith) hdj
        (by linarith [k₁.trans k₂])
      (hΛ l l.2).2 hb.1
    simp only [Arithmetic.Reg.val5, Arithmetic.Reg.srMem, e_t]
    push_cast at h1 ⊢
    linarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hDependsOnEq : DependsOn (fun ω => E ω ≠ sm2 _ L ω) (I : Set MAI) := fun ω ω' hω => by
      simp only [sm2, dependsIffInr.2 hI hω, dependsIffInr.2 hI' hω]
    have := hgood ⟨p, h₁, h₂⟩ hp E ⟨hE, (smUnivEq hDependsOnEq).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Arithmetic.Reg.erA, e_t]; linarith)

end Arithmetic.E.WidthExpThry

end

end


namespace Arithmetic.E.WidthExpThry
open Arithmetic.E.DnsEstimates

theorem uniformResidueEstimates : SrAr9 := by
  have mean : PrNeZero9 := boxBox (hunifAckMem spanNotErase hcInj hGStep) top10
  have steps : SrAr5 := arLeRfl neZeroMonomial hbaseOrder orderBd mean
  have root : SrAr6 := arLeRfl2 hbaseOrder orderBd namesSz steps
  have base : SrAr4 := arLeRfl3 hbaseOrder orderBd dependsOn7 (locHat dependsOn7)
  have zeroStep : SrAr := powZeroOneMul hbaseOrder orderBd root
    (insertNamePos spanNotErase) zModLoc base zModLoc3 zModLoc2 smZMod54
  have pre : PrNeZero8 := preHx hxMod
  have inductionData : PrNeZero10 :=
    succPre toNNRealToNNRealCoe pre (casesZero2 hxMod pre) hEInd
  have succStep : SrAr3 := lamBd25 hbaseOrder orderBd
    (accAdm hbaseOrder orderBd dependsOn7 smLam) base hyZMod hyZMod2 hGStep2
    inductionData zAbel (valSz dependsOn7) zModLoc zModLoc2 locLoc2
  have small : SrAr2 := admRound hbaseOrder orderBd tEqSupp
  exact @leastSymNe (numSucc hbaseOrder zeroStep succStep small)
    (fibreWide (logFm arLeRfl5
      (logRed arLeRfl5 arLeRfl4 haveLeRfl eval9 (htposBd logUnfold distA4) logLtLtLe)
      (smEvalIff logUnfold distA4 algClosZMod3 eval9 (unfoldCons smHj))))

end Arithmetic.E.WidthExpThry
end

/- P.M34801 -/
section
namespace Arithmetic.AllDegreesForm
open NumberField

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private theorem classNumberIsPrincipal {I : Ideal (𝓞 𝔽)} (hI : I ≠ ⊥) :
    (I ^ classNumber 𝔽).IsPrincipal := by
  have hI' : I ∈ nonZeroDivisors (Ideal (𝓞 𝔽)) := mem_nonZeroDivisors_of_ne_zero hI
  have hpowA : (⟨I ^ classNumber 𝔽, pow_mem hI' _⟩ : nonZeroDivisors (Ideal (𝓞 𝔽))) =
      ⟨I, hI'⟩ ^ classNumber 𝔽 := rfl
  rw [← ClassGroup.mk0_eq_one_iff (pow_mem hI' _), hpowA, map_pow]
  exact pow_card_eq_one

/-- 构造满足乘方条件的 h、M。 -/
theorem powEq_101 (ℓ : ℕ) (hℓ : ℓ.Prime) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    ∃ (h M : ℕ) (α β : 𝓞 𝔽) (m : ℤ), 0 < h ∧ a ^ h = α * β ∧ α ∣ (ℓ : 𝓞 𝔽) ^ M ∧ m ≠ 0 ∧
      ¬ (ℓ : ℤ) ∣ m ∧ β ∣ (m : 𝓞 𝔽) := by
  have hn : Ideal.absNorm (Ideal.span {a}) ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  obtain ⟨k, m, hm, injRingHom⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn ℓ hℓ.one_lt.ne'
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hn (by rw [injRingHom, mul_zero])
  have hcop : IsCoprime ((ℓ ^ k : ℕ) : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (((hℓ.coprime_iff_not_dvd).mpr hm).pow_left k)
  obtain ⟨u, v, huv⟩ := hcop
  have huv' : (u : 𝓞 𝔽) * (ℓ : 𝓞 𝔽) ^ k + (v : 𝓞 𝔽) * (m : 𝓞 𝔽) = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 𝔽) huv
    push_cast at this
    exact this
  have hmem : ((ℓ : 𝓞 𝔽) ^ k * (m : 𝓞 𝔽)) ∈ Ideal.span {a} := by
    have := Ideal.absNorm_mem (Ideal.span {a})
    rw [injRingHom] at this
    push_cast at this
    exact this
  set A : Ideal (𝓞 𝔽) := Ideal.span {a} ⊔ Ideal.span {(ℓ : 𝓞 𝔽) ^ k} with hA
  set B : Ideal (𝓞 𝔽) := Ideal.span {a} ⊔ Ideal.span {(m : 𝓞 𝔽)} with hB
  have hAB : A * B = Ideal.span {a} := by
    apply le_antisymm
    · rw [hA, hB, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
      refine sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left) (sup_le Ideal.mul_le_right ?_)
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
      exact hmem
    · rw [Ideal.span_singleton_le_iff_mem]
      have h1 : (ℓ : 𝓞 𝔽) ^ k * a ∈ A * B :=
        Ideal.mul_mem_mul (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
          (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      have h2 : a * (m : 𝓞 𝔽) ∈ A * B :=
        Ideal.mul_mem_mul (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
          (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      have h3 : a = (u : 𝓞 𝔽) * ((ℓ : 𝓞 𝔽) ^ k * a) + (v : 𝓞 𝔽) * (a * (m : 𝓞 𝔽)) := by
        linear_combination (-a) * huv'
      rw [h3]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)
  have hADistinct_2 : A ≠ ⊥ := by
    intro h0
    have : a ∈ A := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    rw [h0, Ideal.mem_bot] at this
    exact ha this
  have hBDistinct : B ≠ ⊥ := by
    intro h0
    have : a ∈ B := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    rw [h0, Ideal.mem_bot] at this
    exact ha this
  set h := classNumber 𝔽
  have := classNumberIsPrincipal hADistinct_2
  have := classNumberIsPrincipal hBDistinct
  set α := Submodule.IsPrincipal.generator (A ^ h)
  set β' := Submodule.IsPrincipal.generator (B ^ h)
  have hα : Ideal.span {α} = A ^ h := Submodule.IsPrincipal.span_singleton_generator _
  have hβ' : Ideal.span {β'} = B ^ h := Submodule.IsPrincipal.span_singleton_generator _
  have hspanA : Ideal.span {α * β'} = Ideal.span {a ^ h} := by
    rw [← Ideal.span_singleton_mul_span_singleton, hα, hβ', ← mul_pow, hAB,
      Ideal.span_singleton_pow]
  obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.mp hspanA
  refine ⟨h, k * h, α, β' * w, ((m ^ h : ℕ) : ℤ), classNumber_pos 𝔽, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hw, mul_assoc]
  · rw [← Ideal.mem_span_singleton, hα, pow_mul]
    exact Ideal.pow_mem_pow (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) h
  · exact_mod_cast pow_ne_zero h hm0
  · rw [Int.natCast_dvd_natCast]
    exact fun hd => hm (hℓ.dvd_of_dvd_pow hd)
  · rw [Units.mul_right_dvd, ← Ideal.mem_span_singleton, hβ']
    push_cast
    exact Ideal.pow_mem_pow (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) h

end Arithmetic.AllDegreesForm
end

/- P.M08717 -/
section
section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard

variable {n ι κ μ : Type} [Fintype n] [DecidableEq n]

theorem matrixOfApplyEq_2 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S)
    (t : Matrix κ ι ℤ) :
    funcGtCardEq b (matZ S t) = matZ R (matrixAux_109 n t) := by
  ext k i
  simp only [funcGtCardEq, matrixAux_109, matZ, Matrix.of_apply, Matrix.map_apply, map_intCast]
  rw [← Matrix.diagonal_intCast', Matrix.diagonal_apply]
  split_ifs <;> simp

theorem mulEq_348 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype κ]
    (b : Basis n R S)
    (t : Matrix μ κ S) (s : Matrix κ ι S) : funcGtCardEq b (t * s) = funcGtCardEq b t * funcGtCardEq b s := by
  ext k i
  simp only [funcGtCardEq, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply,
    Fintype.sum_prod_type]

theorem addEq_293 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S)
    (t t' : Matrix κ ι S) :
    funcGtCardEq b (t + t') = funcGtCardEq b t + funcGtCardEq b t' := by
  ext k i
  simp [funcGtCardEq]

omit [Fintype n] in
theorem selAux (f : κ → ι) : matrixAux_109 n (selA ℤ f) = selA ℤ (Prod.map f (id : n → n)) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixAux_109, selA, Matrix.of_apply, Prod.map, id, Prod.ext_iff]
  by_cases h : c = a <;> by_cases h' : i = f k <;> simp [h, h', eq_comm]

omit [Fintype n] in
theorem matrixEq_357 [DecidableEq ι] (q : ℤ) : matrixAux_109 n (q • (1 : Matrix ι ι ℤ)) =
    q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixAux_109, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h : a = c <;> by_cases h' : k = i <;> simp [h, h']

private theorem reprEq_25 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (y : 𝓞 𝔽) (i : Fin (finrank ℚ 𝔽)) :
    b.repr (y : 𝔽) i = (ω.repr y i : ℚ) := by
  have hy : (y : 𝔽) = b.equivFun.symm (fun j => (ω.repr y j : ℚ)) := by
    rw [Basis.equivFun_symm_apply]
    conv_lhs => rw [← ω.sum_repr y]
    change algebraMap (𝓞 𝔽) 𝔽 _ = _
    simp [map_sum, b_eq, Int.cast_smul_eq_zsmul]
  rw [hy, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

/-- 求出 funcGtCardEq b (mvPolyFractionRing t) 的等价表达式。 -/
theorem matrixOfApplyEq {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (t : Matrix κ ι (𝓞 𝔽)) :
    funcGtCardEq b (mvPolyFractionRing t) = matZ ℚ (funcGtCardEq ω t) := by
  ext k i
  simp only [funcGtCardEq, mvPolyFractionRing, matZ, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, b_eq]
  rw [← reprEq_25 b_eq]
  rfl

end Arithmetic.AllDegreesForm

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard

section mapInf
variable {n ι κ : Type} [Fintype n] [DecidableEq n]

private theorem selAux_5 {𝔽 : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (f : κ → ι) :
    funcGtCardEq b (selA 𝔽 f) = selA ℚ (Prod.map f (id : n → n)) := by
  ext k i
  by_cases h1 : i.1 = f k.1 <;> by_cases h2 : k.2 = i.2 <;>
    simp [funcGtCardEq, selA, Matrix.one_apply, Prod.ext_iff, h1, h2, eq_comm]

end mapInf

namespace ClosedSubMatrixActData
variable {T T' : CSys} {n : Type} [Fintype n] [DecidableEq n] (h : ClosedSubMatrixActData T T' n) {ι κ : Type}
  [Fintype ι] [Fintype κ]

theorem iffUnfoldClosed (S : T'.Sub ι) : T'.IsPure S ↔ T.IsPure (h.e ι S) := by
  unfold CSys.IsPure
  rw [← h.mem, ← h.o ι, (h.e ι).le_iff_le]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun t => imp_congr_right fun _ => ?_))
  rw [← h.rkEqSm, ← h.rkEqSm, ← (h.e ι).map_inf, (h.e ι).injective.eq_iff]

theorem cardEq_69 (S : T'.Sub ι) : T.locRank (h.e ι S) = Fintype.card n * T'.locRank S := by
  unfold CSys.locRank
  rw [← h.o ι, ← h.rkEqSm, ← h.rel, ENNReal.toReal_mul, ENNReal.toReal_natCast]

include h in
theorem sgProd {ℓ : ℕ} (hT : T.SMSSub ℓ) : T'.SMSSub ℓ := by
  intro ι _ _ S hS q hq
  apply (h.e ι).injective
  rw [h.map, matrixEq_357, h.rkEqSm]
  exact hT _ ((h.mem S).1 hS) q hq

theorem directSumSubmodsEqEquiv (S : T'.Sub ι) (S' : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.directSum S') = (h.e ι S).comap (selA ℤ (Prod.map Sum.inl (id : n → n))) ⊓
      (h.e κ S').comap (selA ℤ (Prod.map Sum.inr (id : n → n))) := by
  rw [SMS.Sub.dirEqComap, (h.e _).map_inf, h.comap, h.comap, selAux, selAux]

theorem submodSystemSubEq_3 : h.e Unit T'.o = T.o.pow (Unit × n) := by
  simpa only [SMS.Sub.nId] using h.o Unit

end ClosedSubMatrixActData

namespace BasisBddLatticeHomSubActData
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {M : FMS.{0} ℚ}
  {N : FMS.{0} 𝔽} (st : BasisBddLatticeHomSubActData b M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem directSumSubmodsEqEquiv (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.directSum S') = (st.e ι S).comap (selA ℚ (Prod.map Sum.inl (id : n → n))) ⊓
      (st.e κ S').comap (selA ℚ (Prod.map Sum.inr (id : n → n))) := by
  rw [SMS.Sub.dirEqComap, map_inf, st.comap, st.comap, selAux_5, selAux_5]

theorem evalDistinctEq_9 (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (matZ 𝔽 t)) = (st.e ι S).map (matZ ℚ (matrixAux_109 n t)) := by
  rw [st.map, matrixOfApplyEq_2]

theorem comapSubmodEq_49 (t : Matrix κ ι ℤ) (S : N.Sub κ) :
    st.e ι (S.comap (matZ 𝔽 t)) = (st.e κ S).comap (matZ ℚ (matrixAux_109 n t)) := by
  rw [st.comap, matrixOfApplyEq_2]

end BasisBddLatticeHomSubActData

/-- 利用外延性证明 S.map (a • (1 : Matrix ι ι K)) = S。 -/
theorem matrixEqS_2 {K : Type} [Field K] {M : FMS.{0} K} {ι : Type} [Fintype ι]
    [DecidableEq ι] {a : K}
    (ha : a ≠ 0) (S : M.Sub ι) : S.map (a • (1 : Matrix ι ι K)) = S := by
  apply Subtype.ext
  rw [SMS.Sub.arAct14, arAct22, arActEqMap, Submodule.map_smul _ _ _ ha, Submodule.map_id]

end Arithmetic.AllDegreesForm

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard

variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω) (ℓ : Nat.Primes) {T' : CSys}
  (h : ClosedSubMatrixActData (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

def NumFieldBasisFinrankActData.subAux_84 (ι : Type) [Fintype ι] : E.B.M.Sub ι →o T'.Sub ι where
  toFun S := (h.e ι).symm (A.realize ℓ (E.st.e ι S))
  monotone' _ _ hS := (h.e ι).symm.monotone ((A.realize ℓ).monotone (OrderHomClass.mono (E.st.e ι) hS))

namespace NumFieldBasisFinrankActData

@[simp] theorem grpOverEq_10 (S : E.B.M.Sub ι) : h.e ι (E.subAux_84 ℓ h ι S) = A.realize ℓ (E.st.e ι S) :=
  (h.e ι).apply_symm_apply _

theorem keyCardEq (S : E.B.M.Sub ι) : T'.IsPure (E.subAux_84 ℓ h ι S) ∧ T'.locRank (E.subAux_84 ℓ h ι S) =
    FMS.rank S := by
  refine ⟨(h.iffUnfoldClosed _).2 (by rw [grpOverEq_10]; exact (A.isPurerank ℓ _).1), ?_⟩
  have key := h.cardEq_69 (E.subAux_84 ℓ h ι S)
  rw [grpOverEq_10, (A.isPurerank ℓ _).2, E.st.logAbs] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm

theorem directSumSubmodsEq_10 (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.subAux_84 ℓ h (ι ⊕ κ) (S.directSum S') = (E.subAux_84 ℓ h ι S).directSum (E.subAux_84 ℓ h κ S') := by
  apply (h.e (ι ⊕ κ)).injective
  rw [h.directSumSubmodsEqEquiv, grpOverEq_10, grpOverEq_10, grpOverEq_10, E.st.directSumSubmodsEqEquiv, ← top_inf_eq ((E.st.e ι S).comap _),
    ← InfRows.sel2 (R := ℚ), ← InfRows.sel2 (R := ℚ), A.realize_inf_comap, A.realize_inf_comap,
    show A.realize ℓ ⊤ = _ from (A.grpPrimes2 ℓ).subE2 A.mass, inf_assoc]
  refine inf_eq_right.2 ?_
  rw [SMS.Sub.iffIffConst]
  intro x hx
  have h1 := (SMS.Sub.comapSmIff2.1 hx.1)
  have h2 := (SMS.Sub.comapSmIff2.1 hx.2)
  rw [SMS.Sub.evalSm3]
  rintro ⟨j | j, m⟩
  · exact SMS.Sub.evalSm3.1 ((A.isPurerank ℓ (E.st.e ι S)).1.2.1 h1) (j, m)
  · exact SMS.Sub.evalSm3.1 ((A.isPurerank ℓ (E.st.e κ S')).1.2.1 h2) (j, m)

theorem comapSubmodEq_26 (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.subAux_84 ℓ h ι (S ⊓ S'.comap (matZ 𝔽 t)) =
        E.subAux_84 ℓ h ι S ⊓ (E.subAux_84 ℓ h κ S').comap t := by
  apply (h.e ι).injective
  rw [grpOverEq_10, map_inf, E.st.comapSubmodEq_49, A.realize_inf_comap, map_inf, h.comap, grpOverEq_10, grpOverEq_10]

theorem appEqAct (a : T'.Action (renamingGroup MAI))
    (ha : ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a.app g S) = (A.localAct ℓ).app g (h.e ι S))
    (g : renamingGroup MAI) (ι : Type)
    [Fintype ι] (S : E.B.M.Sub ι) : a.app g (E.subAux_84 ℓ h ι S) =
        E.subAux_84 ℓ h ι ((E.B.act.hom g).app ι S) := by
  apply (h.e ι).injective
  rw [ha, grpOverEq_10, grpOverEq_10, A.localAct_realize, E.act]

/-- 改写后证明维数的比较关系。 -/
theorem finrankEq_15 (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) :
    (finrank ℚ 𝔽 : ℝ≥0∞) * T'.rel (E.subAux_84 ℓ h κ (S.map (matZ 𝔽 t)))
        ((E.subAux_84 ℓ h ι S).map t) =
      A.localReal ℓ (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S) := by
  have key := h.rel (E.subAux_84 ℓ h κ (S.map (matZ 𝔽 t))) ((E.subAux_84 ℓ h ι S).map t)
  rw [Fintype.card_fin, grpOverEq_10, h.map, grpOverEq_10, E.st.evalDistinctEq_9] at key
  exact key

end NumFieldBasisFinrankActData
end Arithmetic.AllDegreesForm

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard

namespace ClosedSubMatrixActData
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {T T' : CSys} (h : ClosedSubMatrixActData T T' (Fin (finrank ℚ 𝔽)))
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def subAux_88 (t : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) : T'.Sub κ :=
  (h.e κ).symm ((h.e ι X).map (funcGtCardEq ω t))

theorem matrixFinrankEq (t : Matrix κ ι ℤ) (X : T'.Sub ι) : h.subAux_88 ω (matZ (𝓞 𝔽) t) X =
    X.map t := by
  have hc : matZ ℤ (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) = matrixAux_109 (Fin (finrank ℚ 𝔽)) t := by
    ext k i
    simp
  rw [subAux_88, matrixOfApplyEq_2, hc, ← h.map, OrderIso.symm_apply_apply]

theorem mulEq_248 (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.subAux_88 ω (t * s) X = h.subAux_88 ω t (h.subAux_88 ω s X) := by
  rw [subAux_88, subAux_88, subAux_88, OrderIso.apply_symm_apply, SMS.Sub.hIdL, mulEq_348]

theorem mapSupSubmodSystemEq (t : Matrix κ ι (𝓞 𝔽)) (X X' : T'.Sub ι) :
    h.subAux_88 ω t (X ⊔ X') = h.subAux_88 ω t X ⊔ h.subAux_88 ω t X' := by
  rw [subAux_88, subAux_88, subAux_88, (h.e ι).map_sup, SMS.Sub.subSubmodules, (h.e κ).symm.map_sup]

theorem addBound_109 (t t' : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.subAux_88 ω (t + t') X ≤ h.subAux_88 ω t X ⊔ h.subAux_88 ω t' X := by
  rw [subAux_88, subAux_88, subAux_88, ← (h.e κ).symm.map_sup, (h.e κ).symm.le_iff_le, addEq_293]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SMS.Sub.specIffTop.1 hy
  let _ : Module ℤ T.W := T.mod
  rw [arAct5]
  exact add_mem (SMS.Sub.iffIffConst.1 le_sup_left (SMS.Sub.specIffTop.2 ⟨x, hx, rfl⟩))
    (SMS.Sub.iffIffConst.1 le_sup_right (SMS.Sub.specIffTop.2 ⟨x, hx, rfl⟩))

end ClosedSubMatrixActData

namespace NumFieldBasisFinrankActData
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω) (ℓ : Nat.Primes) {T' : CSys}
  (h : ClosedSubMatrixActData (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

/-- 给出 h.subAux_88 ω t (E.subAux_84 ℓ h ι S) 的上界。 -/
theorem grpOverLeIffLeLe (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι) :
    h.subAux_88 ω t (E.subAux_84 ℓ h ι S) ≤ E.subAux_84 ℓ h κ (S.map (mvPolyFractionRing t)) := by
  change (h.e κ).symm ((h.e ι (E.subAux_84 ℓ h ι S)).map (funcGtCardEq ω t)) ≤
    (h.e κ).symm (A.realize ℓ (E.st.e κ (S.map (mvPolyFractionRing t))))
  rw [grpOverEq_10, (h.e κ).symm.le_iff_le, E.st.map, matrixOfApplyEq E.b_eq]
  exact A.map_realize_le ℓ _ _

end NumFieldBasisFinrankActData
end Arithmetic.AllDegreesForm

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard

namespace NumFieldBasisFinrankActData
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω) (ℓ : Nat.Primes) {T' : CSys}
  (h : ClosedSubMatrixActData (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽)))

private theorem matrixEq_519 (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (E.st.e Unit S).map (matZ ℚ (funcGtCardEq ω (Matrix.of fun _ _ : Unit => c))) = E.st.e Unit S := by
  have hc' : (algebraMap (𝓞 𝔽) 𝔽 c) ≠ 0 := by simpa using hc
  have ht : mvPolyFractionRing (Matrix.of fun _ _ : Unit => c) =
      (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix Unit Unit 𝔽) := by
    ext i j
    simp [mvPolyFractionRing]
  rw [← matrixOfApplyEq E.b_eq, ← E.st.map, ht, matrixEqS_2 hc']

private theorem grpOverBound_15 (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (A.realize ℓ (E.st.e Unit S)).map (funcGtCardEq ω (Matrix.of fun _ _ : Unit => c)) ≤
        A.realize ℓ (E.st.e Unit S) := by
  have key := A.map_realize_le ℓ (funcGtCardEq ω (Matrix.of fun _ _ : Unit => c)) (E.st.e Unit S)
  rwa [matrixEq_519 E c hc S] at key

/-- 由双向不等式得到维数的等式。 -/
private theorem grpOverEq_23 (a : 𝓞 𝔽) (ha : a ≠ 0) (S : E.B.M.Sub Unit) :
    A.realize ℓ (E.st.e Unit S) ⊓ ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map
        (funcGtCardEq ω (Matrix.of fun _ _ : Unit => a)) =
      (A.realize ℓ (E.st.e Unit S)).map (funcGtCardEq ω (Matrix.of fun _ _ : Unit => a)) := by
  classical
  set T := (A.pl ℓ).T
  set CoeffZero := A.realize ℓ (E.st.e Unit S)
  set O := T.o.pow (Unit × Fin (finrank ℚ 𝔽))
  set R := funcGtCardEq ω (Matrix.of fun _ _ : Unit => a)
  have hpure := (A.isPurerank ℓ (E.st.e Unit S)).1
  have hC : CoeffZero ∈ T.C _ := hpure.1
  have hordBound_2 : O ∈ T.C _ := CSys.hSSIdMem
  -- 分两个方向证明不等式，再由反对称性得到相等。
  refine le_antisymm ?_ (le_inf (grpOverBound_15 E ℓ a ha S) (SMS.Sub.monoE _ hpure.2.1))
  set Y := CoeffZero ⊓ O.map R
  have hY : Y ∈ T.C _ := (T.C _).inf_mem hC (T.map_mem_C R O hordBound_2)
  set Z := O ⊓ Y.comap R
  have hZImpl : Z ∈ T.C _ := T.inf_comap_mem_C R O hordBound_2 Y hY
  have algMap154 : Z.map R = Y := by
    rw [SMS.Sub.comapSm2]
    exact inf_eq_right.2 inf_le_right
  obtain ⟨a', ha'⟩ : a ∣ (((Algebra.norm ℤ a).natAbs : ℕ) : 𝓞 𝔽) := by
    have key := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton] at key
    exact Ideal.mem_span_singleton.1 key
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ)
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [q] using hN
  have hSubtypeDistinct : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero, Nat.cast_eq_zero, Int.natAbs_eq_zero] at ha'
    exact hN ha'
  set R' := funcGtCardEq ω (Matrix.of fun _ _ : Unit => a')
  have hCardLeR : R' * R = q • (1 : Matrix (Unit × Fin (finrank ℚ 𝔽)) (Unit × Fin (finrank ℚ 𝔽)) ℤ) := by
    have e1 : (Matrix.of fun _ _ : Unit => a') * (Matrix.of fun _ _ : Unit => a) =
        matZ (𝓞 𝔽) (q • (1 : Matrix Unit Unit ℤ)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, matZ,
        Matrix.map_apply, Matrix.smul_apply, Subsingleton.elim i j, Matrix.one_apply_eq,
            smul_eq_mul, mul_one]
      rw [mul_comm, ← ha']
      exact (Int.cast_natCast _).symm
    show funcGtCardEq ω _ * funcGtCardEq ω _ = _
    rw [← mulEq_348, e1, matrixOfApplyEq_2, matrixEq_357]
    exact Matrix.ext fun i j => by simp only [matZ, Matrix.map_apply, Int.cast_id]
  have h1 : Z.map (q • 1) = T.scale (padicValInt ℓ q) Z := A.sgProd ℓ Z hZImpl q hq
  have h2 : CoeffZero ⊓ O.map (q • 1) = T.scale (padicValInt ℓ q) CoeffZero := by
    rw [A.sgProd ℓ O hordBound_2 q hq]
    exact hpure.2.2 _ (Nat.cast_nonneg _)
  have h3 : Z.map (q • 1) ≤ CoeffZero ⊓ O.map (q • 1) := by
    rw [← hCardLeR, ← SMS.Sub.hIdL, ← SMS.Sub.hIdL, algMap154]
    exact le_inf ((SMS.Sub.monoE _ inf_le_left).trans (grpOverBound_15 E ℓ a' hSubtypeDistinct S))
      (SMS.Sub.monoE _ inf_le_right)
  rw [h1, h2] at h3
  rw [← algMap154]
  exact SMS.Sub.monoE _ ((CSys.monotoneA _ hZImpl hC).1 h3)

/-- 利用外延性证明素进赋值的等式。 -/
theorem relEqENNReal_15 (hs : E.PrimesSubCond_9 fun _ _ _ => True) (a : 𝓞 𝔽) (S : E.B.M.Sub Unit)
    (ha : a ≠ 0) :
    T'.rel (E.subAux_84 ℓ h Unit S) (h.subAux_88 ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * FMS.rank S) := by
  classical
  have hidx := hs ℓ Unit S a trivial ha
  have e1 : (a • (1 : Matrix Unit Unit (𝓞 𝔽))) = Matrix.of fun _ _ => a := by
    ext i j
    simp
  rw [e1] at hidx
  simp only [AGG.localReal] at hidx
  rw [matrixEq_519 E a ha S] at hidx
  have hrel := h.rel (E.subAux_84 ℓ h Unit S) (h.subAux_88 ω (Matrix.of fun _ _ : Unit => a) T'.o)
  have hopAux : h.e Unit (h.subAux_88 ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map
          (funcGtCardEq ω (Matrix.of fun _ _ : Unit => a)) := by
    rw [ClosedSubMatrixActData.subAux_88, OrderIso.apply_symm_apply, h.submodSystemSubEq_3]
  rw [E.grpOverEq_10, hopAux, ← (A.pl ℓ).T.rel_inf,
    grpOverEq_23 E ℓ a ha S, hidx, Fintype.card_fin] at hrel
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  rw [show (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / finrank ℚ 𝔽 * FMS.rank S =
      padicValInt ℓ (Algebra.norm ℤ a) * FMS.rank S / finrank ℚ 𝔽 by
        ring, ENNReal.ofReal_div_of_pos hd,
    ENNReal.ofReal_natCast, ENNReal.eq_div_iff (by exact_mod_cast hd.ne')
        (ENNReal.natCast_ne_top _)]
  exact hrel

end NumFieldBasisFinrankActData
end Arithmetic.AllDegreesForm

end

end
end

/- P.M00347 -/
section
section

open scoped NNReal ENNReal BigOperators Kronecker
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard

section Stable
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {M : FMS.{0} ℚ} {N : FMS.{0} 𝔽}

private theorem matrixEq_207 {ι : Type} [DecidableEq ι] (a : 𝔽) :
    funcGtCardEq b (a • (1 : Matrix ι ι 𝔽)) = (1 : Matrix ι ι ℚ) ⊗ₖ Algebra.leftMulMatrix b a := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : k = i
  · subst h
    simp [funcGtCardEq]
  · simp [funcGtCardEq, h]

private theorem selEq_3 {ι κ : Type} (f : κ → ι) :
    funcGtCardEq b (selA 𝔽 f) = selA ℚ fun p : κ × n => (f p.1, p.2) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : l' = l
    · subst h'
      simp [funcGtCardEq, selA]
    · simp [funcGtCardEq, selA, h', Matrix.one_apply_ne (Ne.symm h')]
  · simp [funcGtCardEq, selA, h]

private theorem submodSystemBound_9 {ι : Type} [Fintype ι] [DecidableEq ι] (U : M.Sub ι) (a : 𝔽) :
    (SMS.Sub.pi fun _ : n => U).map (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽))) ≤ SMS.Sub.pi fun _ :
        n => U := by
  rw [matrixEq_207]
  exact BasisProd.subBd23 _ U

omit [Algebra ℚ 𝔽] in
private theorem matrixLeS_2 {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    S.map (a • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [actE, arEqEval]
  exact S.1.smul_mem a hx

omit [DecidableEq n] in
private theorem cardNeZero_8 [Nonempty n] : (Fintype.card n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

namespace BasisBddLatticeHomSubActData
variable (st : BasisBddLatticeHomSubActData b M N) [Nonempty n]

omit [Nonempty n] in
private theorem matrixBound_17 {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    (st.e ι S).map (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽))) ≤ st.e ι S := by
  rw [← st.map]
  exact OrderHomClass.mono _ (matrixLeS_2 S a)

include st in
private theorem iffOrderHomClassMono {ι : Type} [Fintype ι] {S T : N.Sub ι} : st.e ι S ≤ st.e ι T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono _ h⟩
  have l : FMS.rank (S ⊓ T) = FMS.rank S := by
    have e := congrArg FMS.rank (show st.e ι (S ⊓ T) = st.e ι S by rw [map_inf, inf_eq_left.2 h])
    rw [st.logAbs, st.logAbs] at e
    exact mul_left_cancel₀ (cardNeZero_8 (n := n)) e
  rcases (inf_le_left : S ⊓ T ≤ S).lt_or_eq with lt | eq
  · exact absurd l (FMS.strictrank lt).ne
  · exact inf_eq_left.1 eq

private theorem injectiveAux_7 {ι : Type} [Fintype ι] : Function.Injective (st.e ι) := fun _ _ h =>
  le_antisymm (st.iffOrderHomClassMono.1 h.le) (st.iffOrderHomClassMono.1 h.ge)

open Classical in
private def lift {ι : Type} [Fintype ι] (S : M.Sub (ι × n)) : N.Sub ι :=
  if h : ∃ T, st.e ι T = S then h.choose else ⊥

omit [Nonempty n] in
private theorem subtypeEqP {ι : Type} [Fintype ι] {S : M.Sub (ι × n)} (h : ∃ T, st.e ι T = S) :
    st.e ι (st.lift S) = S := by
  simp only [lift, h, ↓reduceDIte]
  exact h.choose_spec

omit [Nonempty n] in
private theorem subEqSubmSys2 {ι : Type} [Fintype ι] (U : M.Sub ι) : ∃ T, st.e ι T = SMS.Sub.pi fun _ :
    n => U := by
  classical exact st.gEqInl _ (submodSystemBound_9 U)

omit [Nonempty n] in
private theorem toRingEqMap (φ : M.toSMS.Hom M.toSMS) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    ∃ T, st.e ι T = φ.app _ (st.e ι S) := by
  classical
  refine st.gEqInl _ fun a => ?_
  rw [← φ.app_map]
  exact φ.mono (st.matrixBound_17 S a)

private def castEqLast (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι where
  toFun U := st.lift (SMS.Sub.pi fun _ : n => U)
  monotone' U V h := st.iffOrderHomClassMono.1 (by
    rw [st.subtypeEqP (st.subEqSubmSys2 U), st.subtypeEqP (st.subEqSubmSys2 V)]
    exact SMS.Sub.subBd5 fun _ => h)

private theorem submodSystemEq_32 {ι : Type} [Fintype ι] (U : M.Sub ι) :
    st.e ι (st.castEqLast ι U) = SMS.Sub.pi fun _ : n => U :=
  st.subtypeEqP (st.subEqSubmSys2 U)

private def subAux_141 (φ : M.toSMS.Hom M.toSMS) (ι : Type) [Fintype ι] (S : N.Sub ι) : N.Sub ι :=
  st.lift (φ.app _ (st.e ι S))

omit [Nonempty n] in
private theorem appEq_49 (φ : M.toSMS.Hom M.toSMS) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι (st.subAux_141 φ ι S) = φ.app _ (st.e ι S) :=
  st.subtypeEqP (st.toRingEqMap φ S)

private def inj2 (φ : M.toSMS.Hom M.toSMS) : N.toSMS.Hom N.toSMS where
  app ι _ :=
    { toFun := st.subAux_141 φ ι
      map_sup' := fun S T => st.injectiveAux_7 (by simp only [map_sup, appEq_49])
      map_inf' := fun S T => st.injectiveAux_7 (by simp only [map_inf, appEq_49])
      map_top' := st.injectiveAux_7 (by simp only [map_top, appEq_49])
      map_bot' := st.injectiveAux_7 (by simp only [map_bot, appEq_49]) }
  app_map t S := st.injectiveAux_7 (by
    show st.e _ (st.subAux_141 φ _ (S.map t)) = st.e _ ((st.subAux_141 φ _ S).map t)
    simp only [st.map, appEq_49, φ.app_map])
  app_comap t S := st.injectiveAux_7 (by
    show st.e _ (st.subAux_141 φ _ (S.comap t)) = st.e _ ((st.subAux_141 φ _ S).comap t)
    simp only [st.comap, appEq_49, φ.app_comap])

private theorem injectiveEqEqApp (φ : M.toSMS.Hom M.toSMS) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι ((st.inj2 φ).app ι S) = φ.app _ (st.e ι S) :=
  st.appEq_49 φ S

private def mulQuotient {G : Type} [Group G] (a : SMS.Action G M.toSMS)
    (hlg : ∀ g ι [Fintype ι] (S : M.Sub ι), FMS.rank ((a.hom g).app ι S) = FMS.rank S) :
        FMS.AppD G N where
  hom g := st.inj2 (a.hom g)
  one ι _ S := st.injectiveAux_7 (by rw [injectiveEqEqApp, a.one])
  mul g h ι _ S := st.injectiveAux_7 (by simp only [injectiveEqEqApp, a.mul])
  logAbs g ι _ S := mul_left_cancel₀ (cardNeZero_8 (n := n))
      (by rw [← st.logAbs, ← st.logAbs, injectiveEqEqApp, hlg])

private theorem mulLeftCancelSumConstEq {ι : Type} [Fintype ι] (U : M.Sub ι) : FMS.rank (st.castEqLast ι U) =
    FMS.rank U := by
  refine mul_left_cancel₀ (cardNeZero_8 (n := n)) ?_
  rw [← st.logAbs, submodSystemEq_32, FMS.smsEqSum]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem topEq_39 {ι : Type} [Fintype ι] : st.castEqLast ι ⊤ = ⊤ :=
  st.injectiveAux_7 (by rw [submodSystemEq_32, SMS.Sub.subEqTop7, map_top])

private theorem injectiveMapInfEq {ι : Type} [Fintype ι] (U V : M.Sub ι) :
    st.castEqLast ι (U ⊓ V) = st.castEqLast ι U ⊓ st.castEqLast ι V :=
  st.injectiveAux_7 (by
    rw [map_inf (st.e ι), submodSystemEq_32, submodSystemEq_32, submodSystemEq_32]
    exact SMS.Sub.subE8 (fun _ => U) fun _ => V)

private theorem submodSystemEq_43 {κ : Type} [Fintype κ] (U : κ → M.Sub Unit) :
    st.e (Unit × κ) (SMS.Sub.pi fun i => st.castEqLast Unit (U i)) = SMS.Sub.pi fun _ : n =>
        SMS.Sub.pi U := by
  rw [SMS.Sub.subEqUniv, map_finset_inf]
  simp only [Function.comp_def, st.comap, st.submodSystemEq_32, selEq_3]
  refine SMS.Sub.ext fun x => ?_
  simp only [SMS.Sub.infE, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    SMS.Sub.comapSmIff2, SMS.Sub.smsIff, Function.comp_apply]
  exact forall_comm

private theorem cardEqSubmodSystem_2 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ 𝔽)
    (U : κ → M.Sub Unit) :
    (Fintype.card n : ℝ) * FMS.rank (⨆ i, SMS.Sub.colImage (fun r => v r i) (st.castEqLast Unit (U i))) =
      FMS.rank (⨆ p : κ × n, SMS.Sub.colImage (fun r => funcGtCardEq b v r p) (U p.1)) := by
  rw [FMS.sms2, ← st.logAbs, st.map, st.submodSystemEq_43]
  exact congrArg FMS.rank (BasisProd.sub38 b v U)

private theorem act4 (A : GsGeo ℚ) (st : BasisBddLatticeHomSubActData b A.M N) :
    A.SubTopPair N (st.castEqLast Unit) (st.mulQuotient A.act A.rank_act) where
  logAbs := st.mulLeftCancelSumConstEq
  top := st.topEq_39
  act g S := st.injectiveAux_7 (by
    show st.e _ ((st.inj2 (A.act.hom g)).app Unit (st.castEqLast Unit S)) = _
    rw [injectiveEqEqApp, submodSystemEq_32, submodSystemEq_32, SMS.Hom.appEqSub])
  pair _ _ _ _ a a' := by
    rw [← injectiveMapInfEq, FMS.subCardEq, FMS.subCardEq, mulLeftCancelSumConstEq]
  power := fun {_} c {_ _} _ _ v x a hx => mul_left_cancel₀ (cardNeZero_8 (n := n)) (by
    rw [st.cardEqSubmodSystem_2, st.cardEqSubmodSystem_2]
    exact A.power c (funcGtCardEq b v) (fun p => x p.1) (fun p => a p.1) fun p j => hx p.1 j)

end BasisBddLatticeHomSubActData
end Stable

/-- 利用外延性证明条件 BasisCondNumFieldCond。 -/
theorem basisFinrank_3 : BasisCondNumFieldCond := by
  intro midNumbers A 𝔽 _ _ ω
  let b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽 := Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) 𝔽 ω
  have : Nonempty (Fin (finrank ℚ 𝔽)) := b.index_nonempty
  obtain ⟨N, ⟨st⟩⟩ := midNumbers 𝔽 _ b A.M
  exact ⟨{ b := b
           b_eq := fun j => Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) 𝔽 ω j
           B := (BasisBddLatticeHomSubActData.act4 A st).cardE
           st := st
           act := fun g _ _ S => st.injectiveEqEqApp (A.act.hom g) S
           ext := st.castEqLast
           zEqW := fun _ _ U => st.submodSystemEq_32 U
           step := fun _ _ => rfl }⟩

end Arithmetic.AllDegreesForm

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module

universe u

section leftMulMatrixAux_3
variable {K G T : Type} [Field K] [CommRing G]

private theorem submodEqTop_18 (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) :
    Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a) = ⊤ := by
  classical
  by_contra hNeA
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hNeA)
  have lin : LinearIndependent K (fun τ : s => ((χ τ : G →* K) : G → K)) :=
    (linearIndependent_monoidHom G K).comp (fun τ : s => (χ τ : G →* K)) fun τ τ' h =>
      Subtype.ext (hχ τ.2 τ'.2 (RingHom.ext fun a => DFunLike.congr_fun h a))
  have coef : ∀ τ : s, f (fun σ => if τ = σ then 1 else 0) = 0 := by
    refine Fintype.linearIndependent_iff.1 lin (fun τ => f (fun σ => if τ = σ then 1 else 0))
        (funext fun a => ?_)
    have h0 : f (fun τ : s => χ τ a) = 0 := hle (Submodule.subset_span ⟨a, rfl⟩)
    rw [LinearMap.pi_apply_eq_sum_univ] at h0
    simpa [Finset.sum_apply, mul_comm] using h0
  exact hf (LinearMap.ext fun v => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [coef])

private def matrixAux_610 {κ μ : Type} (s : Finset T) (R : T → Matrix κ μ K) : Matrix (κ × s) μ K :=
  Matrix.of fun p i => R p.2 p.1 i

variable {μ κ : Type} [Fintype μ] [Fintype κ] {M : FMS.{u} K}

/-- 用归纳法证明Z.map的等式。 -/
private theorem matrixEqSubmodSystem_2 (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s)
    (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z : M.Sub μ}
    (hZImpl : ∀ a, Z.map (ρ a) ≤ Z) :
    Z.map (matrixAux_610 s R) = SMS.Sub.pi fun τ : s => Z.map (R τ) := by
  classical
  have row : ∀ (τ : s) (x : μ → M.W), arAct M.W (R τ) x = fun k => arAct M.W (matrixAux_610 s R) x (k, τ) :=
    fun _ _ => rfl
  -- 分两个方向证明不等式，再由反对称性得到相等。
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact SMS.Sub.smsIff.2 fun τ => ⟨x, hx, row τ x⟩
  · intro x hx
    choose z hz hzx using fun τ : s => SMS.Sub.specIffTop.1 (SMS.Sub.smsIff.1 hx τ)
    have idem : ∀ σ : s, ∃ w ∈ Z.1, ∀ τ : s,
        arAct M.W (R τ) w = (if τ = σ then (1 : K) else 0) • arAct M.W (R τ) (z σ) := by
      intro σ
      have span : ∀ v ∈ Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a),
          ∃ w ∈ Z.1, ∀ τ : s, arAct M.W (R τ) w = v τ • arAct M.W (R τ) (z σ) := by
        intro v hvAux
        induction hvAux using Submodule.span_induction with
        | mem v hvAux =>
          obtain ⟨a, rfl⟩ := hvAux
          exact ⟨arAct M.W (ρ a) (z σ), hZImpl a ⟨z σ, hz σ, rfl⟩,
              fun τ => by rw [← arActE, hR, actE]⟩
        | zero => exact ⟨0, Z.1.zero_mem, fun τ => by simp⟩
        | add v v' _ _ hvAux hv' =>
          obtain ⟨w, hw, e⟩ := hvAux
          obtain ⟨w', hw', e'⟩ := hv'
          exact ⟨w + w', Z.1.add_mem hw hw',
              fun τ => by rw [map_add, e, e', Pi.add_apply, add_smul]⟩
        | smul c v _ hvAux =>
          obtain ⟨w, hw, e⟩ := hvAux
          exact ⟨c • w, Z.1.smul_mem c hw,
              fun τ => by rw [map_smul, e, Pi.smul_apply, smul_eq_mul, mul_smul]⟩
      exact span _ (by rw [submodEqTop_18 s χ hχ]; trivial)
    choose w hw hwz using idem
    refine ⟨∑ σ, w σ, Z.1.sum_mem fun σ _ => hw σ, funext fun p => ?_⟩
    obtain ⟨k, τ⟩ := p
    have h := congrFun (row τ (∑ σ, w σ)) k
    rw [← h, map_sum, Finset.sum_apply]
    simp only [hwz, Pi.smul_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    exact congrFun (hzx τ) k

private theorem relBound_57 (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s)
    (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z Z' : M.Sub μ}
    (hZImpl : ∀ a, Z.map (ρ a) ≤ Z)
    (hZ' : ∀ a, Z'.map (ρ a) ≤ Z') :
    ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) ≤ M.rel Z' Z :=
  calc ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) = ∑ τ : s, M.rel (Z'.map (R τ)) (Z.map (R τ)) :=
        (Finset.sum_coe_sort s _).symm
    _ = M.rel (SMS.Sub.pi fun τ : s => Z'.map (R τ)) (SMS.Sub.pi fun τ : s => Z.map (R τ)) :=
        (MSys.rel12 _ _ _).symm
    _ = M.rel (Z'.map (matrixAux_610 s R)) (Z.map (matrixAux_610 s R)) := by
        rw [matrixEqSubmodSystem_2 s χ hχ R ρ hR hZ', matrixEqSubmodSystem_2 s χ hχ R ρ hR hZImpl]
    _ ≤ M.rel Z' Z := MSys.relBd5 _ _ _ _

end leftMulMatrixAux_3

section Extension
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}

private theorem matrixEqLeftMulMatrix {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype n]
    [DecidableEq n] [DecidableEq ι] (b : Basis n R S) (a : S) (k i : ι) (j j' : n) :
    funcGtCardEq b (a • (1 : Matrix ι ι S)) (k, j) (i, j') = if k =
        i then Algebra.leftMulMatrix b a j j' else 0 := by
  by_cases h : k = i
  · subst h
    simp [funcGtCardEq]
  · simp [funcGtCardEq, h]

private theorem mulEq_580 (L : Type) [CommRing L] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : matZ L (s * t) = matZ L s * matZ L t :=
  Matrix.map_mul (f := Int.castRingHom L)

private theorem leftMulMatrixIntegerBlock {n ι κ : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
    (t : Matrix κ ι ℤ) :
    funcGtCardEq b (matZ 𝔽 t) = matZ ℚ (matrixAux_109 n t) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [funcGtCardEq, matrixAux_109, matZ, Matrix.of_apply, Matrix.map_apply]
  rw [map_intCast (Algebra.leftMulMatrix b), ← Matrix.diagonal_intCast]
  by_cases h : j = j'
  · subst h
    simp
  · simp [h]

private theorem reprEq_3 {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽)
    (j : Fin (finrank ℚ 𝔽)) : b.repr (y : 𝔽) j = (ω.repr y j : ℚ) := by
  have e : (y : 𝔽) = ∑ i, ((ω.repr y i : ℤ) : ℚ) • b i := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

private theorem matrixEq_589 {ι : Type} [DecidableEq ι] {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽}
    (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    funcGtCardEq b ((a : 𝔽) • (1 : Matrix ι ι 𝔽)) =
        matZ ℚ (funcGtCardEq ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [matrixEqLeftMulMatrix, matZ, Matrix.map_apply]
  split_ifs
  · rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb, ← reprEq_3 hb]
    push_cast
    rfl
  · simp

private theorem matrixEq_631 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (a : 𝓞 𝔽)
    (t : Matrix κ ι ℤ) :
    funcGtCardEq ω (a • (1 : Matrix κ κ (𝓞 𝔽))) * matrixAux_109 (Fin (finrank ℚ 𝔽)) t =
      matrixAux_109 (Fin (finrank ℚ 𝔽)) t * funcGtCardEq ω (a • (1 : Matrix ι ι (𝓞 𝔽))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixEqLeftMulMatrix, matrixAux_109, mul_comm]

private theorem matrixFinrankEqFinrankBound (π : Pair 𝔽) {κ : Type} [Fintype κ] [DecidableEq κ] (a : 𝓞 𝔽) :
    matrixFinrank ω π κ * matZ (AlgClosZMod π.1) (funcGtCardEq ω (a • (1 : Matrix κ κ (𝓞 𝔽)))) =
        π.rkBd a • matrixFinrank ω π κ := by
  ext k ⟨i, j⟩
  have key : ∑ j', π.rkBd (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : AlgClosZMod π.1) =
      π.rkBd a * π.rkBd (ω j) := by
    have h1 : ∀ j', π.rkBd (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : AlgClosZMod π.1) =
        π.rkBd ((Algebra.leftMulMatrix ω a j' j) • ω j') := fun j' => by
          rw [map_zsmul, zsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl fun j' _ => h1 j', ← map_sum, ← map_mul]
    congr 1
    simp only [Algebra.leftMulMatrix_eq_repr_mul]
    exact ω.sum_repr (a * ω j)
  by_cases h : k = i
  · subst h
    simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixFinrank, matrixEqLeftMulMatrix, matZ, key]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixFinrank, matrixEqLeftMulMatrix, matZ, h]

private theorem matrixFinrankEq_4 (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ) :
    matZ (AlgClosZMod π.1) t * matrixFinrank ω π ι =
        matrixFinrank ω π κ * matZ (AlgClosZMod π.1) (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) := by
  classical
  ext k ⟨i, j⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixFinrank, matrixAux_109, matZ, mul_comm]

end Extension

section Stable
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω)

private theorem matrixBound_159 {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ) (a : 𝓞 𝔽) :
    (E.st.e μ U).map (matZ ℚ (funcGtCardEq ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤ E.st.e μ U := by
  rw [← matrixEq_589 E.b_eq, ← E.st.map]
  refine OrderHomClass.mono (E.st.e μ) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [actE, arEqEval]
  exact U.1.smul_mem _ hx

private theorem redBound_7 (P : Nat.Primes) {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ)
    (a : 𝓞 𝔽) :
    (A.red P (E.st.e μ U)).map (matZ (AlgClosZMod P) (funcGtCardEq ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤
      A.red P (E.st.e μ U) :=
  (A.map_red_le_and_rel_le P _ _).1.trans ((A.red P).monotone (matrixBound_159 E U a))

end Stable

/-- 改写后证明条件 ArithAllDegreesFormCond_49。 -/
theorem primeMatrix : ArithAllDegreesFormCond_49 := by
  intro prime A 𝔽 _ _ ω E P s ι κ _ _ t S
  classical
  have hY : E.st.e κ (S.map (matZ 𝔽 t)) =
      (E.st.e ι S).map (matZ ℚ (matrixAux_109 (Fin (finrank ℚ 𝔽)) t)) := by
    rw [E.st.map, leftMulMatrixIntegerBlock]
  refine le_trans ?_ (A.map_red_le_and_rel_le P (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)).2
  have e1 : ∀ τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P, E.polyE ⟨P, τ⟩ (S.map (matZ 𝔽 t)) =
      (A.red P ((E.st.e ι S).map (matZ ℚ (matrixAux_109 (Fin (finrank ℚ 𝔽)) t)))).map
          (matrixFinrank ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [NumFieldBasisFinrankActData.polyE, hY]
  have e2 : ∀ τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P, (E.polyE ⟨P, τ⟩ S).map (matZ _ t) =
      ((A.red P (E.st.e ι S)).map (matZ (AlgClosZMod P) (matrixAux_109 (Fin (finrank ℚ 𝔽)) t))).map
          (matrixFinrank ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [NumFieldBasisFinrankActData.polyE, SMS.Sub.hIdL, SMS.Sub.hIdL, matrixFinrankEq_4]
  simp only [e1, e2]
  have hZ' : ∀ a : 𝓞 𝔽, (A.red P ((E.st.e ι S).map (matZ ℚ (matrixAux_109 (Fin (finrank ℚ 𝔽)) t)))).map
      (matZ (AlgClosZMod P) (funcGtCardEq ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        A.red P ((E.st.e ι S).map (matZ ℚ (matrixAux_109 (Fin (finrank ℚ 𝔽)) t))) := fun a => by
    rw [← hY]
    exact redBound_7 E P _ a
  have hZImpl : ∀ a : 𝓞 𝔽, ((A.red P (E.st.e ι S)).map
      (matZ (AlgClosZMod P) (matrixAux_109 (Fin (finrank ℚ 𝔽)) t))).map
      (matZ (AlgClosZMod P) (funcGtCardEq ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        (A.red P (E.st.e ι S)).map (matZ (AlgClosZMod P) (matrixAux_109 (Fin (finrank ℚ 𝔽)) t)) := fun a => by
    rw [SMS.Sub.hIdL, ← mulEq_580, matrixEq_631, mulEq_580, ← SMS.Sub.hIdL]
    exact SMS.Sub.monoE _ (redBound_7 E P S a)
  refine relBound_57 s (fun τ => Pair.rkBd ⟨P, τ⟩) ?_ (fun τ => matrixFinrank ω ⟨P, τ⟩ κ)
    (fun a => matZ (AlgClosZMod P) (funcGtCardEq ω (a • (1 : Matrix κ κ (𝓞 𝔽)))))
        (fun τ a => matrixFinrankEqFinrankBound ⟨P, τ⟩ a)
    hZImpl hZ'
  intro τ _ τ' _ h
  exact (prime 𝔽 P).2 τ τ' fun a => DFunLike.congr_fun h a

end Arithmetic.AllDegreesForm

end

end
end

/- P.M08980 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.modularCard Arithmetic.BinaryForms

def elimInl (r : ℕ) : BinaryForms.IhCases r → ArithAllDegreesFormCarrier r :=
  Sum.elim (fun i => Sum.inl ((5 : Fin 10).succAbove i)) Sum.inr

def inlAux_19 (r : ℕ) : ℕ → ArithAllDegreesFormCarrier r
  | 0 => .inl 7
  | _ + 1 => .inl 0

def submodAux_151 (q s l m κ : ℕ) : ℕ → ℕ
  | 0 => submodAux_77 s l m
  | _ + 1 => submodMaxBeta_3 1 q s l m κ 1

def mvPolyAux_67 {R : Type} [CommRing R] {q : ℕ} (g₀ : R) (θ : Fin q → R) : MvPolynomial (Fin 2) R :=
  C g₀ * ∏ v, (X 1 - C (θ v) * X 0)

def PrimeIsUnitCond : Prop :=
  ∀ q s l m κ r k : ℕ, PrimeInfiniteCond_2 q s l m κ → 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l →
      cardAux 1 q r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : WittVectorSubfieldCarrier p) (θ : Fin q → WittVectorSubfieldCarrier p) (s₀ n₀ M : WittVectorSubfieldCarrier p),
        IsUnit g₀ →
      Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
      ∀ τ : ArithAllDegreesFormCarrier r → ℝ, (∀ x, 0 ≤ τ x) →
      ∃ E : ℕ, grpOver p (fun _ : ArithAllDegreesFormCarrier r => m + 1) (ResGeo.PFC p) (X (.inl 0) ^ E) ∈
        submodSubfield_6 p (m + 1) k (mvPolyAux_33 r (submodMaxBeta_2 q m) (mvPolyAux_67 g₀ θ) s₀ n₀ M) (inlAux_19 r)
          (submodAux_151 q s l m κ) τ (stageDegreeBound 1 q r s l m κ (τ ∘ elimInl r)) 2

end Arithmetic.AllDegreesForm.FpDual
end
end
