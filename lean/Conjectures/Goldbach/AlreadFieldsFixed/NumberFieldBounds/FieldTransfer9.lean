import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer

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

/-! 逐层提升数域上的相依关系，以坐标和系数的大小控制高度转移的误差。 -/

/- P.M59432 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF

private theorem powEq_50 {J : ℝ} (hJA : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast hJA]
  congr 1
  ring

private theorem powLeExp_18 {u : ℕ} (hu : 5 ≤ u) :
    ((2 ^ (u + 2) : ℕ) : ℝ) ≤ Real.exp u := by
  have hl := Real.log_two_lt_d9
  have hAlgNeZero : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu' : (5 : ℝ) ≤ u := by exact_mod_cast hu
  have hle : ((u + 2 : ℕ) : ℝ) * Real.log 2 ≤ u := by
    push_cast
    nlinarith
  calc ((2 ^ (u + 2) : ℕ) : ℝ) = Real.exp (Real.log 2) ^ (u + 2) := by
        rw [Real.exp_log (by norm_num)]; push_cast; ring
    _ = Real.exp (((u + 2 : ℕ) : ℝ) * Real.log 2) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp u := Real.exp_le_exp.2 hle

/-- 给出 √(Real.binEntropy q + q * (x * (11 * t))) 的上界。 -/
private theorem binEntropyLePow_4 {u N x t q : ℝ} (hu : 100 ≤ u) (hN : 1 ≤ N)
    (hNu : N ≤ Real.exp u) (hx : 1 ≤ x) (hxu : x ≤ u) (hut : u ^ 20 ≤ t) (h2u : 2 * u ≤ t)
    (hxt : 2 + 11 * x * t ≤ t ^ 2)
    (hq0Aux : 0 ≤ q) (hq : q ≤ 300 * Real.exp (-10 * t)) :
    √(Real.binEntropy q + q * (x * (11 * t))) ≤ 1 / (40 * u ^ 6 * N * x) := by
  have ht0Aux : 0 ≤ t := le_trans (by positivity) hut
  have hu0 : 0 < u := by linarith
  have he : Real.exp (-10 * t) ≤ 1 / 1000 := by
    rw [show -10 * t = -(10 * t) by ring, Real.exp_neg, one_div]
    have h1 := Real.add_one_le_exp (10 * t)
    have hu2 : (100 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) hu 2
    have : u ^ 2 ≤ u ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact inv_anti₀ (by norm_num) (by linarith)
  have hq1Aux : q ≤ 1 := by linarith
  have hs0 := Real.sqrt_nonneg q
  have hss := Real.mul_self_sqrt hq0Aux
  have hs1 : √q ≤ 1 := Real.sqrt_le_one.mpr hq1Aux
  have hqs : q ≤ √q :=
    calc q = √q * √q := hss.symm
      _ ≤ √q * 1 := mul_le_mul_of_nonneg_left hs1 hs0
      _ = √q := mul_one _
  have subNeZero : Real.exp (-5 * t) ^ 2 = Real.exp (-10 * t) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hsq : √q ≤ 18 * Real.exp (-5 * t) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, subNeZero]; linarith [Real.exp_pos (-10 * t)]⟩
  have hY : Real.binEntropy q + q * (x * (11 * t)) ≤ 18 * t ^ 2 * Real.exp (-5 * t) :=
    calc Real.binEntropy q + q * (x * (11 * t)) ≤ 2 * √q + √q * (x * (11 * t)) :=
          (add_le_add) (APF.ResGeo.AbsLeEqCard.binLeMul hq0Aux hq1Aux)
            (mul_le_mul_of_nonneg_right hqs (by positivity))
      _ = √q * (2 + 11 * x * t) := by ring
      _ ≤ (18 * Real.exp (-5 * t)) * t ^ 2 := mul_le_mul hsq hxt (by positivity) (by positivity)
      _ = 18 * t ^ 2 * Real.exp (-5 * t) := by ring
  have hc : 40 * u ^ 6 * N * x ≤ 40 * u ^ 7 * Real.exp u :=
    calc 40 * u ^ 6 * N * x ≤ 40 * u ^ 6 * Real.exp u * u := by gcongr
      _ = 40 * u ^ 7 * Real.exp u := by ring
  have hu3 : (28800 : ℝ) ≤ u ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hu 3
    norm_num at this
    linarith
  have hWithZeroEq_2 : Real.exp u ^ 2 ≤ Real.exp t := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hte : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hT : 18 * t ^ 2 * (40 * u ^ 6 * N * x) ^ 2 ≤ Real.exp (5 * t) :=
    calc 18 * t ^ 2 * (40 * u ^ 6 * N * x) ^ 2 ≤ 18 * t ^ 2 * (40 * u ^ 7 * Real.exp u) ^ 2 := by
          gcongr
      _ = (28800 * u ^ 14) * t ^ 2 * Real.exp u ^ 2 := by ring
      _ ≤ (u ^ 3 * u ^ 14) * t ^ 2 * Real.exp t := by gcongr
      _ = u ^ 17 * t ^ 2 * Real.exp t := by ring
      _ ≤ t * t ^ 2 * Real.exp t := by
          gcongr
          exact (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hut
      _ = t ^ 3 * Real.exp t := by ring
      _ ≤ Real.exp t ^ 3 * Real.exp t := by gcongr
      _ ≤ Real.exp (5 * t) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hcpos : 0 < 40 * u ^ 6 * N * x := by positivity
  refine Real.sqrt_le_iff.2 ⟨by positivity, hY.trans ?_⟩
  rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc 18 * t ^ 2 * Real.exp (-5 * t) * (40 * u ^ 6 * N * x) ^ 2
      = 18 * t ^ 2 * (40 * u ^ 6 * N * x) ^ 2 * Real.exp (-5 * t) := by ring
    _ ≤ Real.exp (5 * t) * Real.exp (-5 * t) := by gcongr
    _ = 1 := by rw [← Real.exp_add]; norm_num

/-- 构造满足对数条件的 𝒬。 -/
private theorem logLtCard {d J t : ℝ} {U : ℕ} (hd : d ≤ Real.exp t) (hJ1 : 1 ≤ J)
    (hJA : J ≤ Real.exp t) (hU : (2 * U ^ 13 : ℝ) < Real.exp t) (ht : 100 ≤ t) :
    ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ t ^ 2) ∧
      d * J ^ 6 < 𝒬.card := by
  set e := Real.exp t with he
  have he1 : 1 ≤ e := Real.one_le_exp (by linarith)
  have he0 : 0 ≤ e := by linarith
  have hte : 1 + t ≤ e := by linarith [Real.add_one_le_exp t]
  have hPowEqBy_164 : (361 : ℝ) ^ 2 ≤ e := by
    have : (361 : ℝ) ^ 2 ≤ t ^ 6 / 720 := by
      have := pow_le_pow_left₀ (by norm_num) ht 6
      linarith
    have h6Aux := Real.pow_div_factorial_le_exp (x := t) (by linarith) 6
    norm_num [Nat.factorial] at h6Aux
    linarith
  refine ⟨Arithmetic.E.primes5 e, fun q hq => ?_, ?_⟩
  · obtain ⟨-, hq1Aux, hq2Aux⟩ := Arithmetic.E.PairUpper.powBoundAux_135 he0 hq
    have hMulLeMulOfNonnegLeftEq_6 : e ≤ e ^ 10 := le_self_pow₀ he1 (by norm_num)
    refine ⟨by exact_mod_cast hU.trans_le (hMulLeMulOfNonnegLeftEq_6.trans hq1Aux), ?_⟩
    have hq0Aux : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
    rw [Real.log_le_iff_le_exp hq0Aux]
    calc ((q : ℕ) : ℝ) ≤ 2 * e ^ 10 := hq2Aux
      _ ≤ Real.exp 1 * Real.exp (10 * t) := by
          gcongr
          · linarith [Real.add_one_le_exp 1]
          · rw [he, ← Real.exp_nat_mul]; norm_num
      _ = Real.exp (1 + 10 * t) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (t ^ 2) := Real.exp_le_exp.2 (by nlinarith)
  · rw [Arithmetic.E.PairUpper.cardEq_44]
    have hc := Arithmetic.E.PairUpper.WinWt.leTransOneLePow e hPowEqBy_164
    have hE1Bound : 1 < e := by linarith
    calc d * J ^ 6 ≤ e * e ^ 6 := by
          gcongr
      _ = e ^ 7 := by ring
      _ < e ^ 9 := pow_lt_pow_right₀ hE1Bound (by norm_num)
      _ ≤ _ := hc

/-- 清除分母后证明条件 CardCondCond_10。 -/
theorem hcardPar : CardCondCond_10 := by
  intro hB A n S₀ S b C Q V U p j₀ J t G Ω hP
  obtain ⟨hlam, hLamEqFieldSimp, -, ⟨hLogNonneg_6, -, -⟩, -, hHcard, hByEq_2, htrAux, hcard, hHcard_3, hHcard_6, hnt⟩ := hB hP
  obtain ⟨⟨hQ, hn, hNLeQ, hParEq, hUt⟩, -, -, ⟨hcongAux_3, hdegAux⟩, ⟨-, -, -, htLeRk⟩, -⟩ := hP.par
  have hLog9 := hP.facBd.logBd7
  obtain ⟨polynomialEqMvPolynomial, hAbove, filterGtElim, hAbove_3, hCardEquiv, -, hAbove_2, eη⟩ := hP.above.eq
  have hN := hP.num
  have hByEq_5 : (20 : ℝ) ≤ J := hP.facBd.hJBound
  have hJ0Aux : 0 ≤ J := by linarith
  set w : ℝ := J ^ (1 / 20 : ℝ)
  have hpowA := powEq_50 hJ0Aux
  have subNeZero_2 : w ^ 20 = J := by rw [hpowA]; norm_num
  have e2 : J ^ (1 / 10 : ℝ) = w ^ 2 := by rw [hpowA]; norm_num
  have e4 : J ^ (1 / 5 : ℝ) = w ^ 4 := by rw [hpowA]; norm_num
  have e5 : J ^ (1 / 4 : ℝ) = w ^ 5 := by rw [hpowA]; norm_num
  have hPowEq_90 : J ^ (11 / 2 : ℝ) = w ^ 110 := by rw [hpowA]; norm_num
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have hVU : V ≤ U := (Nat.le_mul_of_pos_left V (by positivity)).trans hLogNonneg_6
  have hSigma : 100 ≤ U :=
    calc 100 ≤ Q := hQ
      _ ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) Q
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ U := hLogNonneg_6
  have hu : (100 : ℝ) ≤ U := by exact_mod_cast hSigma
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hu0 : (0 : ℝ) < U := by linarith
  have hvAux : (V : ℝ) ≤ U := by exact_mod_cast hVU
  have hPowEqOneLePow_6 : (8 : ℝ) ≤ V := by exact_mod_cast hParEq
  have hMulLeU_2 : 10 * n ≤ U :=
    calc 10 * n ≤ Q * Q := Nat.mul_le_mul (by omega) hNLeQ
      _ = Q ^ 2 := (sq Q).symm
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ U := hLogNonneg_6
  have hnuImpl : (n : ℝ) ≤ U := by exact_mod_cast (show n ≤ U by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNEq_2 : ∀ k ≤ 60, (U : ℝ) ^ k ≤ t := fun k hk => (pow_le_pow_right₀ hu1 hk).trans hUt
  have hut : (U : ℝ) ≤ t := by simpa using hNEq_2 1 (by norm_num)
  have ht1Aux : 1 ≤ t := hu1.trans hut
  have ht0Aux : 0 ≤ t := by linarith
  have hl1Aux : (1 : ℝ) ≤ S.lam := (one_le_pow₀ ht1Aux).trans hlam
  rw [e2] at hLamEqFieldSimp
  rw [e4] at hHcard_3
  rw [e5] at hHcard_6
  have htwAux : t ≤ w := by
    have hPowEqPowBound_2 : t ^ 2 ≤ w ^ 2 :=
      calc t ^ 2 ≤ t ^ 20 * t ^ 29 := by
            rw [← pow_add]; exact pow_le_pow_right₀ ht1Aux (by norm_num)
        _ ≤ S.lam * t ^ 29 := by gcongr
        _ ≤ w ^ 2 := hLamEqFieldSimp
    nlinarith only [hPowEqPowBound_2, ht0Aux, hw1]
  have valuationAux_86 : (S.lam : ℝ) ≤ w ^ 2 :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht1Aux)).trans hLamEqFieldSimp
  have huw : ∀ k ≤ 60, (U : ℝ) ^ k ≤ w := fun k hk => (hNEq_2 k hk).trans htwAux
  have hmul : ∀ (c : ℝ) (k : ℕ), c ≤ 100 → k < 60 → c * (U : ℝ) ^ k ≤ w := fun c k hc hk =>
    calc c * (U : ℝ) ^ k ≤ U * (U : ℝ) ^ k := by gcongr; linarith
      _ = (U : ℝ) ^ (k + 1) := by ring
      _ ≤ w := huw (k + 1) (by omega)
  have hPowEq_315 : ∀ (c : ℝ) (k : ℕ), 0 ≤ c → c ≤ 100 → k < 59 → c * (U : ℝ) ^ k * V ≤ w :=
    fun c k hc0 hc hk =>
    calc c * (U : ℝ) ^ k * V ≤ c * (U : ℝ) ^ k * U := by gcongr
      _ = c * (U : ℝ) ^ (k + 1) := by ring
      _ ≤ w := hmul c (k + 1) hc (by omega)
  have hJV : J ≤ V * J := le_mul_of_one_le_left hJ0Aux (by linarith)
  have hMaxEqLeMaxRight_7 : (2000 : ℝ) ≤ t := by
    have := pow_le_pow_left₀ (by norm_num) hu 2
    linarith [hNEq_2 2 (by norm_num)]
  have hWithZeroEq : (1000 : ℝ) ≤ Real.exp (10 * t) := by linarith [Real.add_one_le_exp (10 * t)]
  have hMulLeMulOfNonnegRightEq_35 := mul_le_mul_of_nonneg_right hnt ht0Aux
  have hte : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hNe : (((2 ^ (U + 2) : ℕ) : ℝ)) ≤ Real.exp U := powLeExp_18 (by omega)
  have hN1 : (1 : ℝ) ≤ ((2 ^ (U + 2) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  refine ⟨⟨hSigma, hn, hMulLeU_2⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩,
    ⟨Real.exp_pos _, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ht1Aux, ?_⟩, ⟨?_, hdegAux, ?_, ?_⟩, ?_⟩
  · change (U : ℝ) ^ 30 ≤ S.lam
    exact (hNEq_2 30 (by norm_num)).trans ((le_self_pow₀ ht1Aux (by norm_num)).trans hlam)
  · change (S.lam : ℝ) ^ 2 / 3 ≤ S.κ
    rw [hCardEquiv, hAbove_3]
    linarith [hN.zilberHeights.1, hN.zilberHeights.2.1]
  · change S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2
    rw [hCardEquiv, hAbove_3]
    exact hN.zilberHeights.2.2.2
  · change U ^ 15 * ⌈(U : ℝ) ^ 9 * S.lam⌉₊ ≤ S.ratFuncSubmodule
    have hx : 1 ≤ (U : ℝ) ^ 9 * S.lam := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) hl1Aux
    have hc : (⌈(U : ℝ) ^ 9 * S.lam⌉₊ : ℝ) ≤ 2 * ((U : ℝ) ^ 9 * S.lam) := by
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ (U : ℝ) ^ 9 * S.lam)]
    have zModCastHom_3 : 2 * (U : ℝ) ^ 24 ≤ t ^ 29 :=
      calc 2 * (U : ℝ) ^ 24 ≤ U * (U : ℝ) ^ 24 := by gcongr; linarith
        _ = (U : ℝ) ^ 25 := by ring
        _ ≤ t := hNEq_2 25 (by norm_num)
        _ ≤ t ^ 29 := le_self_pow₀ ht1Aux (by norm_num)
    have : (U : ℝ) ^ 15 * ⌈(U : ℝ) ^ 9 * S.lam⌉₊ ≤ S.ratFuncSubmodule :=
      calc (U : ℝ) ^ 15 * ⌈(U : ℝ) ^ 9 * S.lam⌉₊ ≤ (U : ℝ) ^ 15 * (2 * ((U : ℝ) ^ 9 * S.lam)) := by
            gcongr
        _ = 2 * (U : ℝ) ^ 24 * S.lam := by ring
        _ ≤ t ^ 29 * S.lam := by gcongr
        _ ≤ w ^ 2 := by linarith
        _ ≤ w ^ 4 := pow_le_pow_right₀ hw1 (by norm_num)
        _ ≤ S.ratFuncSubmodule := hHcard_3
    exact_mod_cast this
  · change (U : ℝ) ^ 16 * (U * (S.lam : ℝ) ^ 2 * (V * J)) ≤ S.TrdegOverCondition
    rw [hAbove_2, hN.TrdegOverCondition, ← subNeZero_2]
    have dep132 := hPowEq_315 1 17 (by norm_num) (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 16 * (U * (S.lam : ℝ) ^ 2 * (V * w ^ 20))
        = (1 * U ^ 17 * V) * (S.lam : ℝ) ^ 2 * w ^ 20 := by ring
      _ ≤ w * (w ^ 2) ^ 2 * w ^ 20 := by gcongr
      _ = w ^ 25 := by ring
      _ ≤ w ^ 60 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 20) ^ 3 := by ring
  · change S.algIndepEqZero ≤ 1
    exact htrAux.trans ((div_le_one (by linarith)).2 ht1Aux)
  · change 2 * U ^ 13 < S.pmin
    rw [hAbove]
    have hp := hN.pmin
    rw [← subNeZero_2] at hp
    have : (2 * U ^ 13 : ℝ) < S₀.pmin :=
      calc (2 * U ^ 13 : ℝ) < U * U ^ 13 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 14 := by ring
        _ ≤ w := huw 14 (by norm_num)
        _ ≤ (w ^ 20) ^ 10 := by rw [← pow_mul]; exact le_self_pow₀ hw1 (by norm_num)
        _ ≤ S₀.pmin := hp
    exact_mod_cast this
  · change (U : ℝ) ^ 60 * (S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 3) ≤ V * J
    rw [polynomialEqMvPolynomial]
    have relIndexAux_2 := hNEq_2 60 le_rfl
    refine le_trans ?_ hJV
    calc (U : ℝ) ^ 60 * (2000 * (S.ratFuncSubmodule : ℝ) ^ 3) = ((U : ℝ) ^ 60 * 2000) * (S.ratFuncSubmodule : ℝ) ^ 3 := by ring
      _ ≤ (t * t) * (w ^ 5) ^ 3 := by gcongr
      _ ≤ (w * w) * (w ^ 5) ^ 3 := by gcongr
      _ = w ^ 17 := by ring
      _ ≤ w ^ 20 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = J := subNeZero_2
  · change (U : ℝ) ^ 15 * S.lamBinEntropy_2 ≤ J ^ (11 / 2 : ℝ)
    rw [hPowEq_90]
    have hl' : S.lamBinEntropy_2 ≤ 24 * (w ^ 20) ^ 5 := by rw [subNeZero_2]; exact hByEq_2
    have zModCastHom_3 := hmul 24 15 (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 15 * S.lamBinEntropy_2 ≤ (U : ℝ) ^ 15 * (24 * (w ^ 20) ^ 5) := by gcongr
      _ = (24 * (U : ℝ) ^ 15) * w ^ 100 := by ring
      _ ≤ w * w ^ 100 := by gcongr
      _ = w ^ 101 := by ring
      _ ≤ w ^ 110 := pow_le_pow_right₀ hw1 (by norm_num)
  · change 40 * S.ratFuncSubmodule * ((U : ℝ) ^ 14 * (U * (S.lam : ℝ) ^ 2 * (V * J))) / S.η ≤ J ^ (11 / 2 : ℝ)
    rw [eη, hN.η, inv_pow, div_inv_eq_mul, hPowEq_90, ← subNeZero_2]
    have hOrderBd := hPowEq_315 40 15 (by norm_num) (by norm_num) (by norm_num)
    calc 40 * S.ratFuncSubmodule * ((U : ℝ) ^ 14 * (U * (S.lam : ℝ) ^ 2 * (V * w ^ 20))) * (w ^ 20) ^ 2
        = (40 * (U : ℝ) ^ 15 * V) * S.ratFuncSubmodule * (S.lam : ℝ) ^ 2 * w ^ 60 := by ring
      _ ≤ w * w ^ 5 * (w ^ 2) ^ 2 * w ^ 60 := by gcongr
      _ = w ^ 70 := by ring
      _ ≤ w ^ 110 := pow_le_pow_right₀ hw1 (by norm_num)
  · change (U : ℝ) ^ 15 * (V * J) ^ 2 ≤ J ^ (11 / 2 : ℝ)
    rw [hPowEq_90, ← subNeZero_2]
    have dep131 := hPowEq_315 1 15 (by norm_num) (by norm_num) (by norm_num)
    have hV2 : (V : ℝ) ^ 2 ≤ (U : ℝ) * V := by rw [sq]; gcongr
    calc (U : ℝ) ^ 15 * (V * w ^ 20) ^ 2 = (U : ℝ) ^ 15 * V ^ 2 * (w ^ 20) ^ 2 := by ring
      _ ≤ (U : ℝ) ^ 15 * (U * V) * (w ^ 20) ^ 2 := by gcongr
      _ = (1 * (U : ℝ) ^ 16 * V) * (w ^ 20) ^ 2 := by ring
      _ ≤ w * (w ^ 20) ^ 2 := by gcongr; exact hPowEq_315 1 16 (by norm_num) (by norm_num) (by norm_num)
      _ = w ^ 41 := by ring
      _ ≤ w ^ 110 := pow_le_pow_right₀ hw1 (by norm_num)
  · change (U : ℝ) ^ 2 * J ^ (11 / 2 : ℝ) < S.card
    rw [hPowEq_90]
    have hc' : (w ^ 20) ^ 8 ≤ S.card := by rw [subNeZero_2]; exact hcard
    calc (U : ℝ) ^ 2 * w ^ 110 < (U : ℝ) ^ 3 * w ^ 110 :=
          mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by linarith) (by norm_num)) (by positivity)
      _ ≤ w * w ^ 110 := by gcongr; exact huw 3 (by norm_num)
      _ = w ^ 111 := by ring
      _ ≤ w ^ 160 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 20) ^ 8 := by ring
      _ ≤ S.card := hc'
  · change Real.exp (-10 * t) ≤ 1 / 1000
    rw [show -10 * t = -(10 * t) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hWithZeroEq
  · change (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) * Real.exp (n * S.real18 - t ^ 2) ≤
      Real.exp (-10 * t)
    rw [filterGtElim, hN.real18]
    have hInjectiveEqBy : n * (11 * t) - t ^ 2 ≤ -20 * t := by linarith
    have hA : (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) ≤ Real.exp (10 * t) :=
      calc (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) ≤ t * Real.exp U := by
            gcongr; exact hNEq_2 20 (by norm_num)
        _ ≤ Real.exp t * Real.exp t := by
            gcongr
        _ = Real.exp (2 * t) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (10 * t) := Real.exp_le_exp.2 (by linarith)
    calc (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) * Real.exp (n * (11 * t) - t ^ 2)
        ≤ Real.exp (10 * t) * Real.exp (-20 * t) := by gcongr
      _ = Real.exp (-10 * t) := by rw [← Real.exp_add]; ring_nf
  · change 0 ≤ S.real18
    rw [filterGtElim, hN.real18]
    linarith
  · change 1 ≤ 2 ^ (U + 2)
    exact Nat.one_le_two_pow
  · change ∀ q, 0 ≤ q → q ≤ 300 * Real.exp (-10 * t) →
      (U : ℝ) * ((2 ^ (U + 2) : ℕ) : ℝ) * S.binBd q ≤ (S.lam : ℝ) / (U : ℝ) ^ 5 / 10
    intro q hq0Aux hq
    have hxt : 2 + 11 * (n : ℝ) * t ≤ t ^ 2 := by linarith
    have h2u : 2 * (U : ℝ) ≤ t := by
      have := mul_le_mul_of_nonneg_right hu hu0.le
      linarith [hNEq_2 2 (by norm_num)]
    have hs := binEntropyLePow_4 hu hN1 hNe hn1 hnuImpl (hNEq_2 20 (by norm_num)) h2u hxt hq0Aux hq
    rw [← hN.real18, ← filterGtElim] at hs
    have hc0 : (0 : ℝ) < 40 * (U : ℝ) ^ 6 * ((2 ^ (U + 2) : ℕ) : ℝ) * n := by positivity
    unfold SubRead.binBd
    calc (U : ℝ) * ((2 ^ (U + 2) : ℕ) : ℝ) *
          (4 * ((S.lam : ℝ) * n) * √(Real.binEntropy q + q * (n * S.real18)))
        ≤ (U : ℝ) * ((2 ^ (U + 2) : ℕ) : ℝ) *
          (4 * ((S.lam : ℝ) * n) * (1 / (40 * (U : ℝ) ^ 6 * ((2 ^ (U + 2) : ℕ) : ℝ) * n))) := by
          gcongr
      _ = (S.lam : ℝ) / (U : ℝ) ^ 5 / 10 := by
          field_simp
          ring
  · change (U : ℝ) ^ 36 * (t + t ^ 2) ≤ V * J
    refine le_trans ?_ hJV
    have pointsAux_13 := hmul 2 36 (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 36 * (t + t ^ 2) ≤ (U : ℝ) ^ 36 * (t ^ 2 + t ^ 2) := by
          gcongr
          exact le_self_pow₀ ht1Aux (by norm_num)
      _ = (2 * (U : ℝ) ^ 36) * t ^ 2 := by ring
      _ ≤ w * w ^ 2 := by gcongr
      _ = w ^ 3 := by ring
      _ ≤ w ^ 20 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = J := subNeZero_2
  · change logFinrank_2 A.F ≤ V * J
    refine le_trans ?_ hJV
    have hToBlocksEqSym : 0 ≤ indicatorEq_3 A.F n := by unfold indicatorEq_3; positivity
    have hdiff := hP.par.size.2.1
    have hQ1Aux : (1 : ℝ) ≤ (Q : ℝ) ^ 100 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ Q))
    rcases le_or_gt 0 (logFinrank_2 A.F) with h0 | h0
    · calc logFinrank_2 A.F ≤ (Q : ℝ) ^ 100 * logFinrank_2 A.F := le_mul_of_one_le_left h0 hQ1Aux
        _ ≤ (Q : ℝ) ^ 100 * (logAux_4 A.F + logFinrank_2 A.F + indicatorEq_3 A.F n) := by
            gcongr
            linarith
        _ ≤ J := htLeRk
    · linarith
  · change (U : ℝ) ≤ t ^ 2
    exact hut.trans (le_self_pow₀ ht1Aux (by norm_num))
  · change FinSupportMonomMvPolyData A S.c₀
    rw [polynomialEqMvPolynomial]
    exact hP.elimA3
  · change (U : ℝ) ^ 50 * (U * (S.lam : ℝ) ^ 2 * (V * J)) ≤ S.TrdegOverCondition
    rw [hAbove_2, hN.TrdegOverCondition, ← subNeZero_2]
    have hPowBound_96 := hPowEq_315 1 51 (by norm_num) (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 50 * (U * (S.lam : ℝ) ^ 2 * (V * w ^ 20))
        = (1 * U ^ 51 * V) * (S.lam : ℝ) ^ 2 * w ^ 20 := by ring
      _ ≤ w * (w ^ 2) ^ 2 * w ^ 20 := by gcongr
      _ = w ^ 25 := by ring
      _ ≤ w ^ 60 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 20) ^ 3 := by ring
  · change S.η ≤ 1
    rw [eη, hN.η, inv_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  · change ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ t ^ 2) ∧
      A.dim * J ^ (11 / 2 : ℝ) < 𝒬.card
    have hMvPolyEqCoeff : J ≤ Real.exp t := (Real.log_le_iff_le_exp (by linarith)).1 hLog9
    have hdU : A.dim ≤ (2 : ℝ) ^ U := by
      have hd := Nat.le_pow_clog (by norm_num : 1 < 2) (Module.finrank ℚ A.F)
      have hc : Nat.clog 2 (Module.finrank ℚ A.F) ≤ U := by
        have := hcongAux_3
        unfold indicator2 at this
        omega
      unfold SmMask.dim
      exact_mod_cast hd.trans (Nat.pow_le_pow_right (by norm_num) hc)
    have hde : A.dim ≤ Real.exp t :=
      calc A.dim ≤ (2 : ℝ) ^ U := hdU
        _ ≤ ((2 ^ (U + 2) : ℕ) : ℝ) := by
            push_cast
            exact pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ Real.exp U := hNe
        _ ≤ Real.exp t := Real.exp_le_exp.2 hut
    have hUe : (2 * U ^ 13 : ℝ) < Real.exp t :=
      calc (2 * U ^ 13 : ℝ) < U * U ^ 13 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 14 := by ring
        _ ≤ t := hNEq_2 14 (by norm_num)
        _ < Real.exp t := by linarith [Real.add_one_le_exp t]
    obtain ⟨𝒬, offAux, hOff_3⟩ := logLtCard hde (by linarith) hMvPolyEqCoeff hUe (by linarith)
    refine ⟨𝒬, offAux, lt_of_le_of_lt ?_ hOff_3⟩
    have h0 : 0 ≤ A.dim := by linarith [A.one_le_dim]
    gcongr
    rw [hPowEq_90, ← subNeZero_2, ← pow_mul]
    exact pow_le_pow_right₀ hw1 (by norm_num)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M78386 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH dep3 DepCond_2)
open Arithmetic.G (InrD mat2)

variable {ι : Type} [Finite ι] [DecidableEq ι]

/-- 分情况证明和式的比较关系。 -/
private theorem sumBound_64 {n : ℕ} {dep : ι → ℕ} (hDepPos_3 : ∀ l, dep l ≤ n) (κ : ℝ)
    (hκ : 0 ≤ κ) (s t : InrD dep → ℝ≥0) (β : InrD dep) (hβ : 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * cardEqT (mat2 dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * cardEqT (mat2 dep) n κ x y * G.wt dep s t y := by
    intro x y
    have : 0 ≤ cardEqT (mat2 dep) n κ x y := by
      unfold cardEqT
      split_ifs <;> positivity
    positivity
  have hj : G.InrD.matDep β < n := G.nBd2 hDepPos_3 β
  have key : ∀ (b : Bool) (u : ℝ≥0), 1 / 2 ≤ u → (u = if b then t β else s β) →
      κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * cardEqT (mat2 dep) n κ x y * G.wt dep s t y := by
    intro b u hu hubAux
    set x₀ : mat2 dep × Fin n := ((β, b), ⟨G.InrD.matDep β, hj⟩)
    have hw : (G.wt (n := n) dep s t x₀ : ℝ) = u := by
      cases b <;> simp [x₀, G.wt, hubAux]
    have hg : cardEqT (mat2 dep) n κ x₀ x₀ = ((G.InrD.matDep β : ℕ) + 1) * κ := by
      simp [cardEqT, x₀]
    have hu' : (1 / 2 : ℝ) ≤ u := by exact_mod_cast hu
    have hj1 : (1 : ℝ) ≤ (G.InrD.matDep β : ℕ) + 1 := by
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (G.InrD.matDep β : ℕ))]
    calc κ / 4 ≤ (u : ℝ) * (((G.InrD.matDep β : ℕ) + 1) * κ) * u := by
          have h1 : κ ≤ ((G.InrD.matDep β : ℕ) + 1) * κ := le_mul_of_one_le_left hκ hj1
          nlinarith [mul_le_mul hu' hu' (by norm_num) (by linarith)]
      _ = (G.wt (n := n) dep s t x₀ : ℝ) * cardEqT (mat2 dep) n κ x₀ x₀ * G.wt dep s t x₀ := by
          rw [hw, hg]
      _ ≤ ∑ y, (G.wt (n := n) dep s t x₀ : ℝ) * cardEqT (mat2 dep) n κ x₀ y * G.wt dep s t y :=
          Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, (G.wt (n := n) dep s t x : ℝ) *
            cardEqT (mat2 dep) n κ x y * G.wt dep s t y)
            (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
            (Finset.mem_univ _)
  rcases hβ with h | h
  · exact key false (s β) h rfl
  · exact key true (t β) h rfl

private theorem stepBoundAux_17 {L : Type*} [CRL L] (w : L2F L) (x x' : ℝ) :
    RLat.rkDist (w.step x) (w.step x') ≤ |RLat.val (w.step x) - RLat.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [RLat.supInfCommEq, RLat.subE3 (w.anti h)]
    exact le_abs_self _
  · rw [RLat.subE3 (w.anti h), abs_sub_comm]
    exact le_abs_self _

/-- 清除分母后证明条件 DepCondCond_15。 -/
theorem depVar : DepCondCond_15 := by
  intro depAux_142 _ _ varArithFamBox A n ι _ _ K dep τ a hK hS N c z s t y l b h hN hw hy hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, cardAux_125, hNV, hNS, -⟩ := Arithmetic.E.BdH.hUSupAtomDeg
  obtain ⟨hyAux_3, hunitAux_4⟩ := hy
  obtain ⟨hWEqPoly, hdegAux⟩ := (varArithFamBox K hK).step c y l hyAux_3
  have hlam := hK.lamStrictBd
  refine ⟨hWEqPoly, ?_, ?_⟩
  · have hmarkedImpl : (100 : ℝ) ≤ K.D₀ := by
      have := hK.powLeF (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (hK.hJBound.trans hK.low.2.2.1)
    push_cast
    linarith
  refine (depAux_142 K.S).mono hunitAux_4 (by push_cast; nlinarith [hK.valueNonneg_10]) fun P hP hPR E hE => ?_
  obtain ⟨hF, hT⟩ := hPR
  have hEImpl : ZMod2 ((P.1 : ℕ) ^ n) a.F E ((90 : ℕ) * K.π) := by exact_mod_cast hE
  have hdy := hT E hEImpl
  have hU : LocU (fun ω α => E α ω) := hE.1
  have hJA := (K.S.cont P hP).matNeZero
  set w := K.S.mvPEqEval (matrixDep_4 K dep z) (G.wt dep s t) P E with starAux_8
  have hsmImpl : K.S.mvPEqEval (matrixDep_4 K dep z) ((N : ℝ≥0) • G.wt dep s t) P E = (N : ℝ≥0) • w :=
    hJA.smul E _ _ _ hU hF
  have hNpos : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with depAux_148
  have hd : dist (A.reduceFil P y') w ≤ K.erA 52 := by
    have hw' : w = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • w) := (inv_smul_smul₀ hNpos.ne' w).symm
    rw [depAux_148, SmMask.resE, hw', ← hsmImpl, RMA.distE]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) *
          dist (A.reduceFil P y) (K.S.mvPEqEval (matrixDep_4 K dep z) ((N : ℝ≥0) • G.wt dep s t) P E)
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.erA 52) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.erA 52 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
  have hnorm : w.rankMes = ProbabilityTheory.gaussianReal 0 (radius w ^ 2).toNNReal :=
    hJA.normal E _ _ hU hF
  set v : ℝ≥0 := (radius w ^ 2).toNNReal with hvdef
  have hvAux : K.lam ^ 2 / 12 ≤ (v : ℝ) := by
    have transvectionAux_6 : radius w ^ 2 =
        ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * cardEqT (mat2 dep) n K.S.κ x y * G.wt dep s t y := by
      rw [← RMA.matEqPow]
      exact hJA.gram E _ _ _ hU hF
    obtain ⟨β, hβ⟩ := hw.2
    have hq4 := sumBound_64 (fun l => (hS.hDepPos l).2) K.S.κ K.S.hValueNonneg_3 s t β hβ
    rw [hvdef, Real.coe_toNNReal _ (sq_nonneg _), transvectionAux_6]
    obtain ⟨k1A, -⟩ := hK.zilberHeights
    linarith
  have hv0Aux : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) hvAux
  have hValEqZeroLtIff_3 : 0 < v := by exact_mod_cast hv0Aux
  have hsq : K.lam / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul hv0Aux.le]
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.pi_gt_three]
  have hSqrtEqSqrtNonneg : K.lam / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul hv0Aux.le]
    exact hsq
  have hstepA : y'.step ((l : ℝ) / N) = y.step l := by
    rw [depAux_148, L2F.stepBd (inv_ne_zero hNpos.ne')]
    congr 1
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    field_simp
  have hr := hK.valPos4 35
  have hR := hNS _ (A.reduceFil P y') w v (K.erA 52) (K.erA 35) ((l : ℝ) / N) hValEqZeroLtIff_3 hr hnorm hd
  rw [SmMask.resEqRed, hstepA] at hR
  have hshift : RLat.rkDist (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * h / K.lam := by
    refine (stepBoundAux_17 w _ _).trans ?_
    rw [hNV _ w v hValEqZeroLtIff_3 hnorm, hNV _ w v hValEqZeroLtIff_3 hnorm]
    refine (cardAux_125 _ _ _ (Real.sqrt_pos.2 hv0Aux)).trans ?_
    have hh : 0 ≤ h := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) hlam]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh, mul_le_mul_of_nonneg_right hl hlam.le]
  have infPlace41 : K.erA 52 / K.erA 35 = 1 / (K.Q : ℝ) ^ 17 := by
    rw [div_eq_div_iff hr.ne' (hK.powBd2 17).ne',
      ← hK.powEq_4 (a := 17) (i := 35) (j := 52) rfl]
    ring
  have hsq2 : 2 * (K.erA 52 / K.erA 35) ^ 2 = 2 / (K.Q : ℝ) ^ 34 := by
    rw [infPlace41, div_pow, one_pow, ← pow_mul]
    ring
  have hradAux : 2 * K.erA 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hSqrtEqSqrtNonneg) (hK.powBd2 35)]
    have h1 := hK.powEq_4 (a := 35) (i := 0) (j := 35) rfl
    rw [RealDep.LamLowDepData.lamEq_3] at h1
    linarith
  have finsuppSingle_53 : 2 / (K.Q : ℝ) ^ 34 + 4 / (K.Q : ℝ) ^ 35 ≤ 1 / (K.Q : ℝ) ^ 32 := by
    have h32 := hK.powBd2 32
    have hMaxEqBy_6 : (K.Q : ℝ) ^ 34 = (K.Q : ℝ) ^ 2 * (K.Q : ℝ) ^ 32 := by ring
    have hPowEq_73 : (K.Q : ℝ) ^ 35 = (K.Q : ℝ) ^ 3 * (K.Q : ℝ) ^ 32 := by ring
    have hQ2Aux : (10000 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) * K.Q := mul_le_mul hK.leTransOnePosLe hK.leTransOnePosLe (by norm_num) hK.starPos.le
        _ = (K.Q : ℝ) ^ 2 := by ring
    have hPowBound_80 : (1000000 : ℝ) ≤ (K.Q : ℝ) ^ 3 :=
      calc (1000000 : ℝ) = 10000 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) ^ 2 * K.Q := mul_le_mul hQ2Aux hK.leTransOnePosLe (by norm_num) (by positivity)
        _ = (K.Q : ℝ) ^ 3 := by ring
    rw [hMaxEqBy_6, hPowEq_73, ← div_div, ← div_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h32.le
    have : 2 / (K.Q : ℝ) ^ 2 ≤ 2 / 10000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQ2Aux
    have : 4 / (K.Q : ℝ) ^ 3 ≤ 4 / 1000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hPowBound_80
    linarith
  change RLat.rkDist (A.polyE P (y.step l)) (w.step b) ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc RLat.rkDist (A.polyE P (y.step l)) (w.step b)
      ≤ RLat.rkDist (A.polyE P (y.step l)) (w.step ((l : ℝ) / N)) +
          RLat.rkDist (w.step ((l : ℝ) / N)) (w.step b) :=
        RLat.relBd4 _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam := by linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard

private theorem addBd39 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    RLat.rkDist (a ⊔ a') (b ⊔ b') ≤ RLat.rkDist a b + RLat.rkDist a' b' := by
  have right := RLat.relLeAddLe2 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [RLat.relBd4 (a ⊔ a') (b ⊔ a') (b ⊔ b'), RLat.relLeAddLe2 a b a']

private theorem addBd31 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    RLat.rkDist (a ⊓ a') (b ⊓ b') ≤ RLat.rkDist a b + RLat.rkDist a' b' := by
  have right := RLat.relLeAddLe a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [RLat.relBd4 (a ⊓ a') (b ⊓ a') (b ⊓ b'), RLat.relLeAddLe a b a']

set_option maxRecDepth 4096 in
/-- 逐步推得 2 * X / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ。 -/
private theorem powBoundAux_309 {A : SmMask} {n : ℕ} {K : RealDep A n} (hK : K.LamLowDepData) {c c' : ℕ} {X : ℝ}
    (hX : X ≤ ((c : ℝ) + c') * K.D₀) (hcc : c + c' ≤ K.Q ^ 9) :
    2 * X / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have hMaxEqLeMaxLeft : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.valuePos_12
  have hq := hK.powBd2 60
  have h9Aux := hK.powLeF (i := 9) (j := 20) (by norm_num)
  have hLeIffValLeVal := (hK.powBd2 9).le
  have e1 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.μ / (K.Q : ℝ) ^ 60 :=
    calc (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ := hK.powLeMul_9
      _ ≤ 1 / (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hK.tr.2 hK.valueNonneg_10
      _ = K.μ / (K.Q : ℝ) ^ 60 := by ring
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 e1
  have e3A : 2 * X ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    have e4 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hD.le
    linarith
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right e3A hq.le).trans e2

set_option maxRecDepth 4096 in
/-- 逐步推得条件 DepCondCond_19。 -/
theorem varArithDep_9 : DepCondCond_19 := by
  intro finishAux A n ι _ _ K dep τ a hK _ T T' U U' ϱ real38 c c' hT
  have algMapGt := finishAux K.S
  obtain ⟨hTMembership_2, natDegreeLeIffCoeffEqZeroCoeffEq, addMembership⟩ := hT
  have hD := hK.valuePos_12
  have hμ := hK.valueNonneg_10
  refine ⟨fun hLamBd3 hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    exact ⟨hTMembership_2, natDegreeLeIffCoeffEqZeroCoeffEq.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      algMapGt.mono addMembership (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP E hE => (hP E hE).trans hLamBd3⟩
  obtain ⟨hHTAux_2, hHTAux_3, hHTAux⟩ := hT'
  obtain ⟨hsum, hsup, hinf, bsup, hBsupBGt⟩ := K.S.bGt.box.sup T T' hTMembership_2 hHTAux_2
  have hε : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 60 := by
    have := hK.powBd2 60
    positivity
  have hX : 4 - A.idlEqP T - A.idlEqP T' ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have hcountA := powBoundAux_309 hK hX hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (4 - A.idlEqP T - A.idlEqP T') / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast
    linarith
  have hAndEq_2 := algMapGt.and (algMapGt.and addMembership hHTAux) (algMapGt.hMulGt bsup hsum hε)
  have hAndEq := algMapGt.and (algMapGt.and addMembership hHTAux) (algMapGt.hMulGt hBsupBGt hsum hε)
  refine ⟨⟨SmMask.smsSup hTMembership_2 hHTAux_2, ?_, algMapGt.mono hAndEq_2 count fun P _ hP E hE => ?_⟩,
    ⟨SmMask.smsInf hTMembership_2 hHTAux_2, ?_, algMapGt.mono hAndEq count fun P _ hP E hE => ?_⟩⟩
  · push_cast
    linarith
  · linarith [addBd39 (A.polyE P T) (A.polyE P T') (U P E) (U' P E),
      RLat.relBd4 (A.polyE P (T ⊔ T')) (A.polyE P T ⊔ A.polyE P T') (U P E ⊔ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]
  · push_cast
    linarith
  · linarith [addBd31 (A.polyE P T) (A.polyE P T') (U P E) (U' P E),
      RLat.relBd4 (A.polyE P (T ⊓ T')) (A.polyE P T ⊓ A.polyE P T') (U P E ⊓ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId DepCond_2)
open Arithmetic.G (InrD mat2)

variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem depGe (hR : ArithCond_7) (hF : DepMatrixDepCond) {a : DepPrimesMatrixDepData K dep τ} (hK : K.LamLowDepData)
    (V : a.DepSubMembershipFinDepData) {g : sgEquiv} {z : ι → K.C → ℤ} {s t : InrD dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : saMvP (submodAux_21 g a.F) (eNNRealId (matrixDep_3 K dep z) a.F) K.π) :
    K.ssrMvP a.F (matrixDep_4 K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.erA 52)
      90 1 := by
  obtain ⟨h₀, -, -, hpullImpl, -⟩ := (hF K).2 dep z 0
  rw [h₀, zero_add] at hpullImpl
  have hoff' : saMvP (submodAux_21 g a.F) (eNNRealId (matrixDep_3 K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have h₁ := (hR K hK a.F (K.mvPIffEval (mat2 dep))).carry a.F (matrixDep_3 K dep z) (matrixDep_4 K dep z) g
    (G.wt dep s t) (V.x s t) (K.erA 60) 99 1 1 a.hElimGt.1 hoff' hpullImpl (V.rep s t hst).2.1
  have h₂ := (hR K hK a.F (matrixDep_4 K dep z)).mono _ _ _ _ _ 90 _ 1 h₁
    (hK.powLeLeOneInvPosLe (i := 52) (j := 60) (by norm_num)) (by norm_num) le_rfl
  simpa using h₂

private theorem stepSpecialisesElim (hS : DepCond_7) {a : DepPrimesMatrixDepData K dep τ} (hK : K.LamLowDepData)
    (depAux_133 : DepTauDep K dep τ) (V : a.DepSubMembershipFinDepData) {g : sgEquiv} {z : ι → K.C → ℤ} {s t : InrD dep → ℝ≥0} (l : ℤ)
    (hw : DepCond_2 s t)
    (h : K.ssrMvP a.F (matrixDep_4 K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t)
      ((1 : ℕ) * K.erA 52) 90 1) :
    a.submodAux_47 (A.cardPos2 g ((V.x s t).step l)) (specialisesElim K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 := by
  have h₁ := hS a hK depAux_133 1 1 z s t (g • V.x s t) l (l : ℝ) 0 one_pos hw h (by simp)
  have e : (1 / (K.Q : ℝ) ^ 32 + 2 * 0 / K.lam) = 1 / (K.Q : ℝ) ^ 32 := by simp
  rw [e] at h₁
  exact h₁

/-- 清除分母后证明条件 DepCondCond_21。 -/
theorem depSubgroupEquiv : DepCondCond_21 := by
  intro hR hF hP hS hO A n ι _ _ K dep τ a hK depAux_133 V
  have exMatFull : ∀ (g : sgEquiv) z s t (l : ℤ), DepCond_2 s t →
      saMvP (submodAux_21 g a.F) (eNNRealId (matrixDep_3 K dep z) a.F) K.π →
      a.submodAux_47 (A.cardPos2 g ((V.x s t).step l)) (specialisesElim K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      (s ≤ t → a.submodAux_47 (A.cardPos2 g ((V.x s t).step l)) (specialisesElim K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3) := by
    intro g z s t l hw hoff
    have hrp := depGe hR hF hK V hw.1 hoff
    refine ⟨stepSpecialisesElim hS hK depAux_133 V l hw hrp, fun hle => stepSpecialisesElim hS hK depAux_133 V l hw ?_⟩
    exact hP K hK a.F z 0 s t _ _ _ _ _ (fun β => Or.inl (hle β)) hrp
  have hadm : ∀ x, a.SrLam x → ExpLogCond K a.q a.PrimrecConstCond 2 x.y := fun x hx l I =>
    (hx.1 l I).trans (by gcongr; norm_num)
  refine ⟨exMatFull, fun x hx => ⟨(exMatFull (a.mv x.y) x.y x.s x.t _ hx.2 (a.submodMatrixDep x.y (hadm x hx))).1,
    ?_⟩⟩
  have hrp := depGe hR hF hK V hx.2.1 (a.submodMatrixDep x.y (hadm x hx))
  have hIcoInclusion := V.subA x.s x.t x.β
  have hb : |((V.subMemL x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.sig| ≤ 2 * K.erA 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [hIcoInclusion.1, hIcoInclusion.2]
  have h₁ := hS a hK depAux_133 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2 hrp hb
  have e : 2 * (2 * K.erA 4) / K.lam = 4 / (K.Q : ℝ) ^ 4 := by
    rw [RealDep.LamLowDepData.lamEq_4]
    field_simp [hK.lamStrictBd.ne', (hK.powBd2 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.powBd2 4) (hK.relLe (by norm_num))
  have hle : 1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.erA 4) / K.lam ≤ 5 / (K.Q : ℝ) ^ 4 := by
    rw [e]
    have : 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 := by ring
    linarith
  exact (hO a hK depAux_133 _ (V.val x) _ (V.valBd2 x) _ _ _ _ h₁).1 hle le_rfl

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA

namespace DepCond_9

theorem oneBound_65 (A : SmMask) (T : A.M.Sub Unit) : radius (L2F.ofLatEl T).negShift ≤ 1 := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have h₁ := L2F.rBd2 hm (L2F.ofLatEl T)
  have h₂ : radius (L2F.ofLatEl T) ^ 2 ≤ 1 := (L2F.pow5 T).trans_le ((L2F.leTopNonnegLe T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (valNN _)).1 h₂)

theorem mulLeMulOfNonnegRight_3 {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ) {z : ι → K.C → ℤ} (hz : a.IntLog z) :
    ExpLogCond K a.q a.PrimrecConstCond 2 z := fun l I =>
  (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end DepCond_9

open DepCond_9

/-- 清除分母后证明条件 DepCondCond_18。 -/
theorem depBGt : DepCondCond_18 := by
  intro finishAux_2 arithmeticCond liouvilleAux_6 liouvilleAux_10 A n ι _ _ K dep τ a hK hS V z x hz hx htLeRk
  have bGt := arithmeticCond K hK
  have existsUnivEqConvLhs := finishAux_2 K.S a.F
  obtain ⟨injectiveWord, hdegAux, hLevelFrame⟩ := liouvilleAux_10 a hK hS V x hx htLeRk
  have hEvalEq_23 : K.SubmodSubmodCondCond (((1 : ℕ) : ℝ≥0) • L2F.ofLatEl (x.eval V.val)) :=
    (bGt.ind 1 _ 0 injectiveWord hdegAux hK.matrixZModEqPow (bGt.mono 0 1 0 bGt.zero zero_le_one)).1
  have algMap147 := bGt.mv (a.mv z)⁻¹ _ hEvalEq_23.1
  have hmid := algMap147.2.2.2.2 hEvalEq_23
  have hinv := ((liouvilleAux_6 K).2 dep z 0).2.2.1
  have carrier18 := ((liouvilleAux_6 K).2 dep (-z) 0).2.2.2.1.1
  have hIndepEq_12 : K.S.NatDegreeBddDegreeCond_2 a.F (((1 : ℕ) : ℝ≥0) • L2F.ofLatEl (x.eval V.val))
      (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π + K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    existsUnivEqConvLhs.mono _ _ _ _ _ _ _ (hLevelFrame 1) le_rfl (by linarith [hK.arithmeticOrder.1])
      (mul_le_mul_of_nonneg_right (hK.relLe (by norm_num)) hK.valueNonneg_10)
  have hsh := existsUnivEqConvLhs.move (matrixDep_3 K dep z) (matrixDep_3 K dep (-z)) (a.mv z) _ _ _ _ _ a.hElimGt.1
    (a.submodMatrixDep z (mulLeMulOfNonnegRight_3 a hz)) carrier18 hinv hIndepEq_12
  have htop := a.top _ _ hmid (by positivity) hsh
  have hvol : (A.natNeEval2 a.q).intE (a.mv z • a.Λ) = 0 := (A.intE3 a.q (a.mv z) a.Λ).1.trans a.intE
  have h₃ := K.S.bGt.twist.ind a.q (a.mv z • a.Λ) (x.eval V.val) ((1 : ℕ) : ℝ≥0) hvol
  have h₁ := (K.S.bGt.twist.inv a.q (a.mv z) a.Λ).2 _ hmid.1
  rw [smul_inv_smul, h₃] at h₁
  have hΨ : a.matDep2 z (x.eval V.val) =
      -A.logAux_2 a.q a.Λ ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • L2F.ofLatEl (x.eval V.val)) := by
    rw [← h₁]
    simp [DepPrimesMatrixDepData.matDep2]
  have hn : radius ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • L2F.ofLatEl (x.eval V.val)).negShift ≤ 1 := by
    rw [algMap147.2.1, L2F.eqNeSimpEq, val3]
    simpa using oneBound_65 A (x.eval V.val)
  have hJA := hK.valuePos_3
  have e₁ : K.erA 10 * K.J * radius ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • L2F.ofLatEl (x.eval V.val)).negShift ≤
      K.erA 10 * K.J := mul_le_of_le_one_right (mul_nonneg (hK.valPos4 10).le hJA.le) hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.lam * K.J * (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) = K.erA 4 * K.J := by
    have := hK.powBd2 15
    have := hK.powBd2 4
    simp only [RealDep.erA, RealDep.lam, Nat.cast_one]
    field_simp
  have e₃ : K.erA 10 + K.erA 4 + K.erA 40 ≤ K.erA 2 := by
    linarith [hK.powLeLeOneInvPosLe (i := 3) (j := 10) (by norm_num), hK.powLeLeOneInvPosLe (i := 3) (j := 4) (by norm_num),
      hK.powLeLeOneInvPosLe (i := 3) (j := 40) (by norm_num), hK.mulBoundAux_6 (i := 2) (j := 3) (by norm_num),
      hK.valPos4 3]
  have e₄ := mul_le_mul_of_nonneg_right e₃ hJA.le
  rw [hΨ]
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end
end

/- P.M91517 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits NumberField modularCard

namespace LogFinrankSubmodCond

private theorem powEq_50Local91517 {J : ℝ} (hJA : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast hJA]
  congr 1
  ring

private theorem powEq_279 {J : ℝ} (hJA : 0 ≤ J) :
    ∃ v : ℝ, 0 ≤ v ∧ J = v ^ 20 ∧ J ^ (1 / 10 : ℝ) = v ^ 2 ∧ J ^ (1 / 5 : ℝ) = v ^ 4 ∧
      J ^ (3 / 5 : ℝ) = v ^ 12 ∧ J ^ (5 / 4 : ℝ) = v ^ 25 := by
  refine ⟨J ^ (1 / 20 : ℝ), Real.rpow_nonneg hJA _, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [powEq_50Local91517 hJA] <;> norm_num

end LogFinrankSubmodCond

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
/-- 清除分母后证明条件 ArithAllDegreesFormCond_36。 -/
theorem hcardPar_2 : ArithAllDegreesFormCond_36 := by
  intro hf pb A n S₀ S b C Q V U p j₀ J t G Ω hP
  obtain ⟨htlAux, hlt, -, ⟨hLogNonneg_6, -, hHcard_5⟩, hmgAux, hHcard, hByEq_2, htrAux, hcard, isLtAux_6, -, hnt⟩ := pb hP
  obtain ⟨hParEq_2, hn0Aux, hNLeQ, hParEq, hUt⟩ := hP.par.hLe_4
  obtain ⟨hc₀, hPowEq_31, hValueNonneg_30, hlam, hκ, -, hMaxBound_2, hη⟩ := hP.above.eq
  obtain ⟨-, -, -, hPowLeJ_5⟩ := hP.par.size
  have hByEq_5 : (20 : ℝ) ≤ J := hP.facBd.hJBound
  have hJ0Aux : 0 ≤ J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  obtain ⟨v, hv0Aux, hJvAux, h10Aux, h5, dualCond_5, hLogEqLogLeSubOneOfPos⟩ := LogFinrankSubmodCond.powEq_279 hJ0Aux
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast hParEq_2
  have hq1Aux : (1 : ℝ) ≤ Q := by linarith
  have hq0Aux : (0 : ℝ) < Q := by linarith
  have hLogBound_46 : (Q : ℝ) ^ 100 ≤ U := by
    have mvPowerSeriesPderiv_2 : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans hLogNonneg_6
    exact_mod_cast mvPowerSeriesPderiv_2
  have hu : (100 : ℝ) ≤ U := hq.trans ((le_self_pow₀ hq1Aux (by norm_num)).trans hLogBound_46)
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hut : ∀ k ≤ 60, (U : ℝ) ^ k ≤ t := fun k hk => (pow_le_pow_right₀ hu1 hk).trans hUt
  have ht1Aux : 1 ≤ t := (one_le_pow₀ hu1).trans hUt
  have ht0Aux : 0 ≤ t := by linarith
  have hqt : ∀ k ≤ 300, (Q : ℝ) ^ k ≤ t := fun k hk =>
    calc (Q : ℝ) ^ k ≤ (Q : ℝ) ^ 300 := pow_le_pow_right₀ hq1Aux hk
      _ = ((Q : ℝ) ^ 100) ^ 3 := by ring
      _ ≤ (U : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hLogBound_46 3
      _ ≤ t := hut 3 (by norm_num)
  rw [h10Aux] at hlt
  have hLamNonneg_2 : (0 : ℝ) ≤ S.lam := S.lam.2
  have hLamLeOne : (1 : ℝ) ≤ S.lam := (one_le_pow₀ ht1Aux).trans htlAux
  have hPowEq_272 : ∀ k ≤ 49, t ^ k ≤ v ^ 2 := fun k hk =>
    calc t ^ k ≤ t ^ 49 := pow_le_pow_right₀ ht1Aux hk
      _ = t ^ 20 * t ^ 29 := by ring
      _ ≤ S.lam * t ^ 29 := by gcongr
      _ ≤ v ^ 2 := hlt
  have hLamEqLeMulOfOneLeRight : (S.lam : ℝ) ≤ v ^ 2 := (le_mul_of_one_le_right hLamNonneg_2 (one_le_pow₀ ht1Aux)).trans hlt
  have htv : t ≤ v := by
    have h2 : t ^ 2 ≤ v ^ 2 := hPowEq_272 2 (by norm_num)
    exact (pow_le_pow_iff_left₀ ht0Aux hv0Aux (by norm_num)).1 h2
  have hv1 : 1 ≤ v := ht1Aux.trans htv
  have hvv : ∀ {a c : ℕ}, a ≤ c → v ^ a ≤ v ^ c := fun h => pow_le_pow_right₀ hv1 h
  have hqv : ∀ k ≤ 300, ∀ m ≠ 0, (Q : ℝ) ^ k ≤ v ^ m := fun k hk m hm =>
    ((hqt k hk).trans htv).trans (le_self_pow₀ hv1 hm)
  have hPowEq_313 : t ≤ v ^ 2 := by simpa using hPowEq_272 1 (by norm_num)
  have hPowEq_314 : v ^ 2 ≤ J := hJvAux ▸ hvv (by norm_num)
  have htJ : t ≤ J := hPowEq_313.trans hPowEq_314
  have hLamEqFieldSimp : (S.lam : ℝ) ≤ J := hLamEqLeMulOfOneLeRight.trans hPowEq_314
  have real60 : ∀ k ≤ 300, (Q : ℝ) ^ k ≤ J := fun k hk => (hqt k hk).trans htJ
  have hρ : (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 2 := Nat.floor_le (by positivity)
  have kAux : (0 : ℝ) ≤ ⌊v ^ 2⌋₊ := Nat.cast_nonneg _
  have hLamEqOneLeMulOfOneLeOfOneLe : 1 ≤ (U : ℝ) ^ 9 * S.lam := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) hLamLeOne
  have isIntegralIntermediateField_3 : ((expLogFinrank S V U J t).ρ : ℝ) ≤ 2 * (U : ℝ) ^ 9 * S.lam := by
    have := Nat.ceil_lt_add_one (R := ℝ) (a := (U : ℝ) ^ 9 * S.lam) (by linarith)
    change ((⌈(U : ℝ) ^ 9 * S.lam⌉₊ : ℕ) : ℝ) ≤ _
    linarith
  have hCeilPosEq_3 : 1 ≤ (expLogFinrank S V U J t).ρ := Nat.ceil_pos.2 (lt_of_lt_of_le one_pos hLamEqOneLeMulOfOneLeOfOneLe)
  have sqrt22 : (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((expLogFinrank S V U J t).ρ : ℝ)) ≤ v ^ 2 :=
    calc (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((expLogFinrank S V U J t).ρ : ℝ))
          ≤ (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * (2 * (U : ℝ) ^ 9 * S.lam)) := by gcongr
      _ = S.lam * ((Q : ℝ) ^ 167 * (2 * (U : ℝ) ^ 9)) := by ring
      _ ≤ S.lam * (t * t) := by
          gcongr
          · exact hqt 167 (by norm_num)
          · calc 2 * (U : ℝ) ^ 9 ≤ U * (U : ℝ) ^ 9 := by gcongr; linarith
              _ = (U : ℝ) ^ 10 := by ring
              _ ≤ t := hut 10 (by norm_num)
      _ ≤ S.lam * t ^ 29 := by
          rw [← sq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1Aux (by norm_num)) hLamNonneg_2
      _ ≤ v ^ 2 := hlt
  have mvPowerSeriesPderiv : (Ω.r : ℝ) ≤ U := by exact_mod_cast hHcard_5
  obtain ⟨-, -, -, -, -, -, -, hPowEqCastNonneg, -⟩ := hf (0 : 𝓞 A.F) 0
  have hUnfoldEq_27 : 0 ≤ indicatorEq_3 A.F n := by unfold indicatorEq_3; positivity
  have hParEq_3 : 0 ≤ logAux_4 A.F := hP.par.size.2.1
  have hLogFinrankEq_8 : (Q : ℝ) * logFinrank_2 A.F ≤ J :=
    calc (Q : ℝ) * logFinrank_2 A.F ≤ (Q : ℝ) ^ 100 * logFinrank_2 A.F := by
          gcongr; exact le_self_pow₀ hq1Aux (by norm_num)
      _ ≤ (Q : ℝ) ^ 100 * (logAux_4 A.F + logFinrank_2 A.F + indicatorEq_3 A.F n) := by
          gcongr; linarith
      _ ≤ J := hPowLeJ_5
  have hLogFinrankEqBy_2 : logFinrank_2 A.F ≤ J / Q := by
    rw [le_div_iff₀ hq0Aux, mul_comm]; exact hLogFinrankEq_8
  refine
    { hLe_4 := hParEq_2
      nStrictBound := hn0Aux
      addBd6 := hNLeQ
      hJBound := real60 60 (by norm_num)
      powBd15 := ?_
      zilberHeights := ?_
      tr := ?_
      lamBinEnt := ?_
      low := ?_
      lamBinEntropy_2 := ?_
      logBd := ?_
      arithmeticOrder := ?_
      logDetEqMax := ?_
      subA := ?_
      nodes := ?_
      cardGt2 := ?_
      field := ?_
      depth := hP.par.depth.2.2 }
  ·
    change (Q : ℝ) ^ 60 ≤ (S.lam : ℝ)
    exact (hqt 60 (by norm_num)).trans ((le_self_pow₀ ht1Aux (by norm_num)).trans htlAux)
  ·
    change (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2
    rw [hκ, hlam]
    obtain ⟨k1A, k2A, -, k4⟩ := hP.num.zilberHeights
    exact ⟨k1A.trans k2A, k4⟩
  ·
    change S.algIndepEqZero ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    refine ⟨htrAux.trans (one_div_le_one_div_of_le (by positivity) (hqt 60 (by norm_num))), ?_⟩
    rw [hη, hP.num.η, inv_pow, one_div]
    exact inv_anti₀ (by positivity) ((real60 60 (by norm_num)).trans (le_self_pow₀ hJ1 (by norm_num)))
  ·
    change S.lamBinEnt ≤ J / (Q : ℝ) ^ 60
    rw [dualCond_5] at hmgAux
    rw [le_div_iff₀ (by positivity)]
    have h8Aux : (Q : ℝ) ^ 60 ≤ v ^ 8 := hqv 60 (by norm_num) 8 (by norm_num)
    calc S.lamBinEnt * (Q : ℝ) ^ 60 ≤ v ^ 12 * v ^ 8 := mul_le_mul hmgAux h8Aux (by positivity) (by positivity)
      _ = J := by rw [hJvAux]; ring
  ·
    change Q ^ 200 * ⌊J ^ (1 / 10 : ℝ)⌋₊ ≤ S.ratFuncSubmodule ∧
      (Q : ℝ) ^ 200 * ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) * J ^ 2 ≤ S.TrdegOverCondition ∧ J ≤ J ^ 2 ∧
        (S.lam : ℝ) ≤ ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ)
    rw [h10Aux]
    have hPowEq_326 : (Q : ℝ) ^ 200 ≤ v ^ 2 := (hqt 200 (by norm_num)).trans hPowEq_313
    have h4 : (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 4 :=
      calc (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 2 * v ^ 2 := mul_le_mul hPowEq_326 hρ kAux (by positivity)
        _ = v ^ 4 := by ring
    refine ⟨?_, ?_, le_self_pow₀ hJ1 (by norm_num), ?_⟩
    · have : (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ S.ratFuncSubmodule := h4.trans (h5 ▸ isLtAux_6)
      exact_mod_cast this
    · rw [hMaxBound_2, hP.num.TrdegOverCondition]
      calc (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) * J ^ 2 ≤ v ^ 4 * J ^ 2 := by gcongr
        _ ≤ J * J ^ 2 := by gcongr; exact hJvAux ▸ hvv (by norm_num)
        _ = J ^ 3 := by ring
    · have hN : (S.lam : ℝ) = ((⌈t ^ b⌉₊ : ℕ) : ℝ) := by rw [hlam]; exact hP.num.lam
      rw [hN]
      exact_mod_cast Nat.le_floor (hN ▸ hLamEqLeMulOfOneLeRight)
  ·
    change 0 ≤ S.lamBinEntropy_2 ∧ (Q : ℝ) ^ 20 * S.lamBinEntropy_2 ≤ J ^ 6 ∧
      (Q : ℝ) ^ 20 * (((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) * J ^ 2) ≤ S.η * J ^ 6
    rw [h10Aux, hη, hP.num.η]
    have h21 : 24 * (Q : ℝ) ^ 20 ≤ J :=
      calc 24 * (Q : ℝ) ^ 20 ≤ Q * (Q : ℝ) ^ 20 := by gcongr; linarith
        _ = (Q : ℝ) ^ 21 := by ring
        _ ≤ J := real60 21 (by norm_num)
    have memComplSingletonIff : (Q : ℝ) ^ 20 ≤ v ^ 2 :=
      (hqt 20 (by norm_num)).trans hPowEq_313
    refine ⟨hHcard, ?_, ?_⟩
    · calc (Q : ℝ) ^ 20 * S.lamBinEntropy_2 ≤ (Q : ℝ) ^ 20 * (24 * J ^ 5) := by gcongr
        _ = (24 * (Q : ℝ) ^ 20) * J ^ 5 := by ring
        _ ≤ J * J ^ 5 := by gcongr
        _ = J ^ 6 := by ring
    · have extAux_18 : J⁻¹ ^ 2 * J ^ 6 = J ^ 4 := by
        have : J ≠ 0 := by linarith
        field_simp
      rw [extAux_18]
      calc (Q : ℝ) ^ 20 * ((⌊v ^ 2⌋₊ : ℝ) * J ^ 2) ≤ v ^ 2 * (v ^ 2 * J ^ 2) := by gcongr
        _ = v ^ 4 * J ^ 2 := by ring
        _ ≤ J ^ 2 * J ^ 2 := by
            gcongr; rw [hJvAux, ← pow_mul]; exact hvv (by norm_num)
        _ = J ^ 4 := by ring
  ·
    change (Q : ℝ) ^ 60 * J ^ 6 < S.card
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr; exact real60 60 (by norm_num)
      _ = J ^ 7 := by ring
      _ < J ^ 8 := pow_lt_pow_right₀ (by linarith) (by norm_num)
      _ ≤ S.card := hcard
  ·
    change 0 < Real.exp (-10 * t) ∧
      (Q : ℝ) ^ 80 * 2 ^ Ω.r * Real.exp (n * S.real18 - t ^ 2) ≤ Real.exp (-10 * t)
    rw [hValueNonneg_30, hP.num.real18]
    refine ⟨Real.exp_pos _, ?_⟩
    have hrtImpl : (Ω.r : ℝ) ≤ t := by linarith [hut 1 (by norm_num), pow_one (U : ℝ)]
    have hAddNeZero : (2 : ℝ) ^ Ω.r ≤ Real.exp t :=
      calc (2 : ℝ) ^ Ω.r ≤ Real.exp 1 ^ Ω.r :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
        _ = Real.exp (Ω.r * 1) := (Real.exp_nat_mul 1 Ω.r).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 (by linarith)
    have hExpEq_33 : (Q : ℝ) ^ 80 ≤ Real.exp t :=
      (hqt 80 (by norm_num)).trans (by linarith [Real.add_one_le_exp t])
    have hlinAux : (n : ℝ) * (11 * t) - t ^ 2 ≤ -20 * t :=
      calc (n : ℝ) * (11 * t) - t ^ 2 = t * (11 * n - t) := by ring
        _ ≤ t * (-20) := mul_le_mul_of_nonneg_left (by linarith) ht0Aux
        _ = -20 * t := by ring
    calc (Q : ℝ) ^ 80 * 2 ^ Ω.r * Real.exp (n * (11 * t) - t ^ 2)
          ≤ Real.exp t * Real.exp t * Real.exp (-20 * t) := by
          gcongr
      _ = Real.exp (-18 * t) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-10 * t) := Real.exp_le_exp.2 (by linarith)
  ·
    change 1 ≤ t ^ 2 ∧ 0 ≤ S.real18 ∧ t ^ 2 + S.real18 ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + 2 * 0 * (Ω.r : ℝ) ≤ J / (Q : ℝ) ^ 12 + 3 * t ^ 2 ∧
        J / (Q : ℝ) ^ 12 + 3 * t ^ 2 ≤ 2 * (J / (Q : ℝ) ^ 12) ∧ (0 : ℝ) ≤ 0
    rw [hValueNonneg_30, hP.num.real18]
    refine ⟨one_le_pow₀ ht1Aux, by linarith, ?_, by simp, ?_, le_rfl⟩
    · rw [le_div_iff₀ (by positivity)]
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ (12 * t ^ 2) * (Q : ℝ) ^ 60 := by
            gcongr; linarith [le_self_pow₀ ht1Aux two_ne_zero]
        _ = t ^ 2 * (12 * (Q : ℝ) ^ 60) := by ring
        _ ≤ t ^ 2 * t := by
            gcongr
            calc 12 * (Q : ℝ) ^ 60 ≤ Q * (Q : ℝ) ^ 60 := by gcongr; linarith
              _ = (Q : ℝ) ^ 61 := by ring
              _ ≤ t := hqt 61 (by norm_num)
        _ = t ^ 3 := by ring
        _ ≤ J := (hPowEq_272 3 (by norm_num)).trans hPowEq_314
    · have hkeyAux : 3 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        calc 3 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (3 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * (Q * (Q : ℝ) ^ 12) := by gcongr; linarith
          _ = t ^ 2 * (Q : ℝ) ^ 13 := by ring
          _ ≤ t ^ 2 * t := by gcongr; exact hqt 13 (by norm_num)
          _ = t ^ 3 := by ring
          _ ≤ J := (hPowEq_272 3 (by norm_num)).trans hPowEq_314
      linarith
  ·
    intro P hPW
    obtain ⟨p1, p2⟩ := hP.num.subA P.1 (hP.above.mem P hPW)
    refine ⟨?_, p2⟩
    change (S.lam : ℝ) ^ 3 ≤ ((P.1 : ℕ) : ℝ)
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := pow_le_pow_left₀ hLamNonneg_2 hLamEqFieldSimp 3
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    change Q ^ 122 ≤ Q ^ 122 ∧ Q ^ 122 * (Q ^ 45 * (expLogFinrank S V U J t).ρ) ≤ ⌊J ^ (1 / 10 : ℝ)⌋₊ ∧
      ((Q ^ 122 : ℕ) : ℝ) * J ^ (5 / 4 : ℝ) ≤ J ^ 2 ∧ 2 * Q ^ 122 < S.pmin ∧
      ((Q ^ 122 : ℕ) : ℝ) ≤ Real.exp (t ^ 2) ∧
      logAux_6 S.c₀ (Q ^ 122) (Q ^ 45 * (expLogFinrank S V U J t).ρ) (Q ^ 122) ≤ J ∧
      20 * (((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ)) ^ 2 * J ≤ J ^ 2 ∧ ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) ≤ J
    rw [h10Aux, hLogEqLogLeSubOneOfPos]
    have hAckBoundEqMulLeOfLeOneLeft : (⌊v ^ 2⌋₊ : ℝ) ≤ J := hρ.trans hPowEq_314
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, hAckBoundEqMulLeOfLeOneLeft⟩
    · apply Nat.le_floor
      push_cast
      exact sqrt22
    · push_cast
      have dep131 : (Q : ℝ) ^ 122 ≤ v ^ 15 := hqv 122 (by norm_num) 15 (by norm_num)
      calc (Q : ℝ) ^ 122 * v ^ 25 ≤ v ^ 15 * v ^ 25 := by gcongr
        _ = J ^ 2 := by rw [hJvAux]; ring
    · rw [hPowEq_31]
      have hp : (2 * (Q : ℝ) ^ 122) < S₀.pmin :=
        calc 2 * (Q : ℝ) ^ 122 < Q * (Q : ℝ) ^ 122 := by gcongr; linarith
          _ = (Q : ℝ) ^ 123 := by ring
          _ ≤ J := real60 123 (by norm_num)
          _ ≤ J ^ 10 := le_self_pow₀ hJ1 (by norm_num)
          _ ≤ S₀.pmin := hP.num.pmin
      exact_mod_cast hp
    · push_cast
      calc (Q : ℝ) ^ 122 ≤ t := hqt 122 (by norm_num)
        _ ≤ t ^ 2 := le_self_pow₀ ht1Aux (by norm_num)
        _ ≤ Real.exp (t ^ 2) := by linarith [Real.add_one_le_exp (t ^ 2)]
    · rw [hc₀]
      unfold logAux_6
      push_cast
      have hClBallMem : (0 : ℝ) ≤ (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((expLogFinrank S V U J t).ρ : ℝ)) := by
        positivity
      generalize (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((expLogFinrank S V U J t).ρ : ℝ)) = X at hClBallMem sqrt22 ⊢
      have hc : 4000 * (Q : ℝ) ^ 122 ≤ v ^ 14 :=
        calc 4000 * (Q : ℝ) ^ 122 ≤ Q * Q * (Q : ℝ) ^ 122 := by gcongr; nlinarith
          _ = (Q : ℝ) ^ 124 := by ring
          _ ≤ v ^ 14 := hqv 124 (by norm_num) 14 (by norm_num)
      calc (2000 : ℝ) * X ^ 2 * Real.log (2 * (Q : ℝ) ^ 122 * X)
            ≤ 2000 * X ^ 2 * (2 * (Q : ℝ) ^ 122 * X) :=
            mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
        _ = (4000 * (Q : ℝ) ^ 122) * X ^ 3 := by ring
        _ ≤ v ^ 14 * (v ^ 2) ^ 3 := by gcongr
        _ = J := by rw [hJvAux]; ring
    · calc 20 * (⌊v ^ 2⌋₊ : ℝ) ^ 2 * J ≤ 20 * (v ^ 2) ^ 2 * J := by gcongr
        _ ≤ v ^ 20 * J := by
            gcongr
            calc 20 * (v ^ 2) ^ 2 ≤ v * v ^ 4 := by rw [← pow_mul]; gcongr; linarith
              _ = v ^ 5 := by ring
              _ ≤ v ^ 20 := hvv (by norm_num)
        _ = J ^ 2 := by rw [← hJvAux]; ring
  ·
    change Q ^ 45 * (expLogFinrank S V U J t).ρ ≤ Q ^ 45 * (expLogFinrank S V U J t).ρ ∧
      1 ≤ (expLogFinrank S V U J t).ρ ∧ (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 * J ≤ J ^ (5 / 4 : ℝ) ∧
      6 * √(((Q ^ 45 * (expLogFinrank S V U J t).ρ : ℕ) : ℝ)) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
    refine ⟨le_rfl, hCeilPosEq_3, ?_, ?_⟩
    · rw [hLogEqLogLeSubOneOfPos]
      have h4 : (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 ≤ v ^ 4 :=
        calc (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 ≤ t ^ 58 * (S.lam : ℝ) ^ 2 := by
              gcongr; exact (hqt 30 (by norm_num)).trans (le_self_pow₀ ht1Aux (by norm_num))
          _ = ((S.lam : ℝ) * t ^ 29) ^ 2 := by ring
          _ ≤ (v ^ 2) ^ 2 := by gcongr
          _ = v ^ 4 := by ring
      calc (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 * J ≤ v ^ 4 * v ^ 20 := by rw [hJvAux]; gcongr
        _ = v ^ 24 := by ring
        _ ≤ v ^ 25 := hvv (by norm_num)
    · push_cast
      have hPowEq_29 : (0 : ℝ) < 6 * (Q : ℝ) ^ 60 := by positivity
      have hs : √((Q : ℝ) ^ 45 * ((expLogFinrank S V U J t).ρ : ℝ)) ≤
          (S.lam : ℝ) / (6 * (Q : ℝ) ^ 60) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [div_pow, le_div_iff₀ (by positivity)]
        have hLamEq_7 : 72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 ≤ S.lam :=
          calc 72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 ≤ Q * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 := by
                gcongr; linarith
            _ = (Q : ℝ) ^ 166 * (U : ℝ) ^ 9 := by ring
            _ ≤ t * t := by gcongr; exacts [hqt 166 (by norm_num), hut 9 (by norm_num)]
            _ = t ^ 2 := by ring
            _ ≤ t ^ 20 := pow_le_pow_right₀ ht1Aux (by norm_num)
            _ ≤ S.lam := htlAux
        calc (Q : ℝ) ^ 45 * ((expLogFinrank S V U J t).ρ : ℝ) * (6 * (Q : ℝ) ^ 60) ^ 2
              ≤ (Q : ℝ) ^ 45 * (2 * (U : ℝ) ^ 9 * S.lam) * (6 * (Q : ℝ) ^ 60) ^ 2 := by gcongr
          _ = S.lam * (72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9) := by ring
          _ ≤ S.lam * S.lam := by gcongr
          _ = (S.lam : ℝ) ^ 2 := by ring
      calc 6 * √((Q : ℝ) ^ 45 * ((expLogFinrank S V U J t).ρ : ℝ))
            ≤ 6 * ((S.lam : ℝ) / (6 * (Q : ℝ) ^ 60)) := by gcongr
        _ = (S.lam : ℝ) / (Q : ℝ) ^ 60 := by field_simp
  ·
    change logFinrank_2 A.F ≤ J ∧ (Ω.r : ℝ) ≤ J / (Q : ℝ) ∧ ∀ I, varLocalHeight (Ω.mon I) ≤ J / (Q : ℝ)
    refine ⟨hLogFinrankEqBy_2.trans (div_le_self hJ0Aux hq1Aux), ?_, fun I => (Ω.le I).trans hLogFinrankEqBy_2⟩
    rw [le_div_iff₀ hq0Aux]
    calc (Ω.r : ℝ) * Q ≤ U * U := by
          gcongr; exact_mod_cast (le_self_pow₀ hq1Aux (by norm_num)).trans hLogBound_46
      _ = (U : ℝ) ^ 2 := by ring
      _ ≤ J := (hut 2 (by norm_num)).trans htJ
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M26161 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits NumberField modularCard
open Arithmetic.E (sm16 LocMes)

variable {A : SmMask} {n : ℕ}

private theorem monoAux_23 (parAux_21 : NumFieldCond_3) (lamAux_85 : SubmodDecCond) (S : SubRead A n) {𝒜 σ : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {Z : 𝒜 → sm16} {w : σ → 𝒜 → A.psIdl}
    {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e p m e' p' m' : ℝ} (h : S.SmBd Z w a y e p m)
    (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') : S.SmBd Z w a y e' p' m' := by
  classical
  exact (parAux_21 S).mono h hm fun P hP hR =>
    (lamAux_85 S P Z w a y e p hP hR).opTgt y e' p' (by simpa using he) hp

private theorem arithmeticAllDegreesForm_63 {R : ℕ} {D D' : ℝ} {y : A.M.F} (h : A.FamInter R D y) (hD : D ≤ D') :
    A.FamInter R D' y :=
  ⟨h.1, h.2.1, h.2.2.trans hD⟩

private theorem powBoundAux_555 {q u l c : ℝ} (hq : 1 ≤ q) (hu : q ^ 100 ≤ u) (hl : 0 ≤ l)
    (hc : c ≤ u) : c * (l / u ^ 5) ≤ l / q ^ 90 := by
  have hu1 : 1 ≤ u := (one_le_pow₀ hq).trans hu
  have hu0 : 0 < u := one_pos.trans_le hu1
  have hLogBound_46 : q ^ 90 ≤ u ^ 4 :=
    ((pow_le_pow_right₀ hq (by norm_num)).trans hu).trans (le_self_pow₀ hu1 (by norm_num))
  calc c * (l / u ^ 5) ≤ u * (l / u ^ 5) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = l / u ^ 4 := by field_simp
    _ ≤ l / q ^ 90 := div_le_div_of_nonneg_left hl (by positivity) hLogBound_46

/-- 利用单调性证明 c * J ^ (11 / 2 : ℝ) ≤ J ^ 6 / q ^ 20。 -/
private theorem powBoundAux_875 {q u J c : ℝ} (hq : 1 ≤ q) (hu : q ^ 100 ≤ u) (hJA : u ^ 36 ≤ J)
    (hc : c ≤ u) : c * J ^ (11 / 2 : ℝ) ≤ J ^ 6 / q ^ 20 := by
  have hu1 : 1 ≤ u := (one_le_pow₀ hq).trans hu
  have hJ0Aux : 0 < J := (one_le_pow₀ hu1).trans_lt' one_pos |>.trans_le hJA
  have hs : u * q ^ 20 ≤ J ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc u * q ^ 20 ≤ u * u :=
          mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hq (by norm_num)).trans hu) (by linarith)
      _ ≤ √J := by
          refine Real.le_sqrt_of_sq_le ?_
          calc (u * u) ^ 2 = u ^ 4 := by ring
            _ ≤ u ^ 36 := pow_le_pow_right₀ hu1 (by norm_num)
            _ ≤ J := hJA
  rw [le_div_iff₀ (by positivity)]
  calc c * J ^ (11 / 2 : ℝ) * q ^ 20 ≤ u * J ^ (11 / 2 : ℝ) * q ^ 20 := by gcongr
    _ = u * q ^ 20 * J ^ (11 / 2 : ℝ) := by ring
    _ ≤ J ^ (1 / 2 : ℝ) * J ^ (11 / 2 : ℝ) := by gcongr
    _ = J ^ 6 := by
      rw [← Real.rpow_add hJ0Aux, show (1 / 2 : ℝ) + 11 / 2 = ((6 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]

private theorem powLeJ {u t l J : ℝ} (hu : 1 ≤ u) (ht : u ^ 60 ≤ t) (hl : t ^ 20 ≤ l)
    (hJA : l * t ^ 29 ≤ J ^ (1 / 10 : ℝ)) (hJ0Aux : 0 ≤ J) : t ^ 49 ≤ J := by
  have ht1Aux : 1 ≤ t := (one_le_pow₀ hu).trans ht
  have hPowEqPowBound_2 : t ^ 49 ≤ J ^ (1 / 10 : ℝ) :=
    calc t ^ 49 = t ^ 20 * t ^ 29 := by ring
      _ ≤ l * t ^ 29 := by gcongr
      _ ≤ J ^ (1 / 10 : ℝ) := hJA
  have hJ1 : 1 ≤ J := by
    by_contra hlt
    have : J ^ (1 / 10 : ℝ) < 1 := Real.rpow_lt_one hJ0Aux (not_le.1 hlt) (by norm_num)
    linarith [one_le_pow₀ (n := 49) ht1Aux]
  calc t ^ 49 ≤ J ^ (1 / 10 : ℝ) := hPowEqPowBound_2
    _ ≤ J ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    _ = J := Real.rpow_one J

private theorem powLeU_2 {Q V U n p r j : ℕ} (hq : 100 ≤ Q) (hj : j + 1 ≤ n) (hn : n ≤ Q)
    (hU : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U) :
    (j + 1) * (30 * n * (6 * n * (p + 1) ^ n + 1) * (r + 1) ^ n) * V * Q ^ 95 ≤ U := by
  have hP1 : 1 ≤ (p + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have hn1 : 1 ≤ n := by omega
  have h7 : 6 * n * (p + 1) ^ n + 1 ≤ 7 * n * (p + 1) ^ n := by
    nlinarith [Nat.mul_le_mul hn1 hP1]
  have hQ : 210 * Q ^ 3 * Q ^ 95 ≤ Q ^ 100 :=
    calc 210 * Q ^ 3 * Q ^ 95 = 210 * Q ^ 98 := by ring
      _ ≤ Q ^ 2 * Q ^ 98 := by gcongr; nlinarith
      _ = Q ^ 100 := by ring
  calc (j + 1) * (30 * n * (6 * n * (p + 1) ^ n + 1) * (r + 1) ^ n) * V * Q ^ 95
      ≤ n * (30 * n * (7 * n * (p + 1) ^ n) * (r + 1) ^ n) * V * Q ^ 95 := by gcongr
    _ = 210 * n ^ 3 * Q ^ 95 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by ring
    _ ≤ 210 * Q ^ 3 * Q ^ 95 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by gcongr
    _ ≤ Q ^ 100 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by gcongr
    _ = Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) := by ring
    _ ≤ U := hU

/-- 以 a * κ * z + l / q ^ 90 * l * J 为上界。 -/
private theorem powBoundAux_694 {q u v l J κ c X a z : ℝ} (hq : 100 ≤ q) (hu : 1 ≤ u)
    (hc : c * v * q ^ 95 ≤ u) (hc0 : 0 ≤ c) (hvAux : 0 ≤ v) (hJA : 0 ≤ J) (hValueNonneg_22 : 0 ≤ κ)
    (hκ : κ ≤ 2 / 5 * l ^ 2) (ha0 : 0 ≤ a) (ha : a ≤ q) (hX : X * q ^ 95 ≤ 3 * J) :
    κ * (a * (z + X)) + c * (l ^ 2 * (v * J) / u) + c * (l ^ 2 * (v * J) / u ^ 3) ≤
      a * κ * z + l / q ^ 90 * l * J := by
  have hq0Aux : 0 < q := by linarith
  have hu0 : 0 < u := by linarith
  have hw : 0 ≤ l ^ 2 * J := by positivity
  have eqnsAux_3 : X ≤ 3 * J / q ^ 95 := by rw [le_div_iff₀ (by positivity)]; exact hX
  have h1 : κ * (a * X) ≤ 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) :=
    calc κ * (a * X) ≤ κ * (a * (3 * J / q ^ 95)) := by gcongr
      _ ≤ 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) := by gcongr
  have h3 : c * (l ^ 2 * (v * J) / u ^ 3) ≤ c * (l ^ 2 * (v * J) / u) := by
    gcongr
    exact le_self_pow₀ hu (by norm_num)
  have h2 : c * (l ^ 2 * (v * J) / u) ≤ l ^ 2 * J / q ^ 95 := by
    rw [mul_div_assoc', div_le_div_iff₀ hu0 (by positivity)]
    calc c * (l ^ 2 * (v * J)) * q ^ 95 = c * v * q ^ 95 * (l ^ 2 * J) := by ring
      _ ≤ u * (l ^ 2 * J) := mul_le_mul_of_nonneg_right hc hw
      _ = l ^ 2 * J * u := by ring
  have hPowEqLeSelfPow_4 : 6 / 5 * q + 2 ≤ q ^ 5 := by
    have : q ^ 2 ≤ q ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have e1 : 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) + 2 * (l ^ 2 * J / q ^ 95) =
      l ^ 2 * J * (6 / 5 * q + 2) / q ^ 95 := by field_simp; ring
  have e2 : l / q ^ 90 * l * J = l ^ 2 * J * q ^ 5 / q ^ 95 := by field_simp
  have h4 : 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) + 2 * (l ^ 2 * J / q ^ 95) ≤
      l / q ^ 90 * l * J := by
    rw [e1, e2]; gcongr
  nlinarith

private theorem powBoundAux_1232 {q u v l J a : ℝ} (hq : 1 ≤ q) (hu : 1 ≤ u) (hvAux : v * q ^ 95 ≤ u)
    (hv0Aux : 0 ≤ v) (hJA : 0 ≤ J) (ha : 0 ≤ a) :
    0 + ((1 : ℕ) : ℝ) * (l ^ 2 * (v * J) / u ^ 3) ≤ a + l / q ^ 90 * l * J := by
  have hq0Aux : 0 < q := by linarith
  have hu0 : 0 < u := by linarith
  have hw : 0 ≤ l ^ 2 * J := by positivity
  have h1 : l ^ 2 * (v * J) / u ^ 3 ≤ l ^ 2 * (v * J) / u :=
    div_le_div_of_nonneg_left (by positivity) hu0 (le_self_pow₀ hu (by norm_num))
  have h2 : l ^ 2 * (v * J) / u ≤ l ^ 2 * J / q ^ 95 := by
    rw [div_le_div_iff₀ hu0 (by positivity)]
    calc l ^ 2 * (v * J) * q ^ 95 = v * q ^ 95 * (l ^ 2 * J) := by ring
      _ ≤ u * (l ^ 2 * J) := mul_le_mul_of_nonneg_right hvAux hw
      _ = l ^ 2 * J * u := by ring
  have h3 : l ^ 2 * J / q ^ 95 ≤ l / q ^ 90 * l * J := by
    rw [show l / q ^ 90 * l * J = l ^ 2 * J / q ^ 90 by ring]
    exact div_le_div_of_nonneg_left hw (by positivity) (pow_le_pow_right₀ hq (by norm_num))
  simp only [Nat.cast_one, one_mul, zero_add]
  linarith

private theorem singleSingleApply (j : Fin n) :
    (cardIffValEq (n := n) (fun _ : Unit => (j : ℕ) + 1) : Unit × Fin n → ℝ≥0) =
      Pi.single ((), j) 1 := by
  funext q
  obtain ⟨⟨⟩, i⟩ := q
  simp [cardIffValEq, Pi.single_apply, Fin.ext_iff]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
/-- 逐点验证条件 ArithAllDegreesFormCond_46。 -/
theorem parAux_8 : ArithAllDegreesFormCond_46 := by
  intro parAux_21 cardFinset_4 lamAux_85 cardFinset_3 wittVector_117 logHt8 finrankAux_26 baseAux_25 hScEqBy A n _ S _ _ Q V U p j₀ J t G Ω hP
  classical
  have hL := finrankAux_26 hP
  have hB := baseAux_25 hP
  have hF := hScEqBy hP
  have hpb := logHt8 hP
  have hParEq_2 : 100 ≤ Q := hP.par.hLe_4.1
  have hNLeQ : n ≤ Q := hP.par.hLe_4.2.2.1
  have hParEq : 8 ≤ V := hP.par.hLe_4.2.2.2.1
  have hQV : Q ^ 100 * V ≤ U := hpb.2.2.2.1.1
  have hOneLeMul_4 : G.r + 1 ≤ U := hpb.2.2.2.1.2.1
  have hFinrankEq_8 : Ω.r ≤ U := hpb.2.2.2.1.2.2
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast hParEq_2
  have hq1Aux : (1 : ℝ) ≤ Q := by linarith
  have hV : (8 : ℝ) ≤ V := by exact_mod_cast hParEq
  have hU : (Q : ℝ) ^ 100 ≤ U := by
    have : Q ^ 100 ≤ U := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hQV
    exact_mod_cast this
  have extAux : (1 : ℝ) ≤ U := (one_le_pow₀ hq1Aux).trans hU
  have hVU : (V : ℝ) * (Q : ℝ) ^ 95 ≤ U := by
    have : V * Q ^ 95 ≤ U := le_trans (by
      calc V * Q ^ 95 ≤ V * Q ^ 100 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
            (by norm_num))
        _ = Q ^ 100 * V := by ring) hQV
    exact_mod_cast this
  have hdSImpl : 0 ≤ logAux_4 A.F := hP.par.size.2.1
  have hFLNePoly : 0 ≤ logFinrank_2 A.F := (cardFinset_4 (F := A.F) 0 0).2.2.2.2.2.2.2.1
  have hfg : 0 ≤ indicatorEq_3 A.F n := by unfold indicatorEq_3; positivity
  have hsum : (Q : ℝ) ^ 100 * (logAux_4 A.F + logFinrank_2 A.F + indicatorEq_3 A.F n) ≤ J :=
    hP.par.size.2.2.2
  have hJ0Aux : 0 ≤ J := le_trans (mul_nonneg (by positivity) (by linarith)) hsum
  have hPowEq_229 : t ^ 49 ≤ J :=
    powLeJ extAux hP.par.hLe_4.2.2.2.2 hpb.1 hpb.2.1 hJ0Aux
  have hLeTransEq_19 : (100 : ℝ) ≤ t :=
    (hq.trans ((le_self_pow₀ hq1Aux (by norm_num)).trans hU)).trans
      ((le_self_pow₀ extAux (by norm_num)).trans hP.par.hLe_4.2.2.2.2)
  have ht1Aux : (1 : ℝ) ≤ t := by linarith
  have hPowEq_237 : (U : ℝ) ^ 36 ≤ J :=
    calc (U : ℝ) ^ 36 ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ extAux (by norm_num)
      _ ≤ t := hP.par.hLe_4.2.2.2.2
      _ ≤ t ^ 49 := le_self_pow₀ ht1Aux (by norm_num)
      _ ≤ J := hPowEq_229
  have ht2Aux : 100 * t ^ 2 ≤ J :=
    calc 100 * t ^ 2 ≤ t * t ^ 2 := by gcongr
      _ = t ^ 3 := by ring
      _ ≤ t ^ 49 := pow_le_pow_right₀ ht1Aux (by norm_num)
      _ ≤ J := hPowEq_229
  have hLogFinrankEqBy_3 : logFinrank_2 A.F ≤ J / (Q : ℝ) ^ 13 := by
    rw [le_div_iff₀ (by positivity)]
    calc logFinrank_2 A.F * (Q : ℝ) ^ 13 ≤ (logAux_4 A.F + logFinrank_2 A.F + indicatorEq_3 A.F n) *
          (Q : ℝ) ^ 100 :=
          mul_le_mul (by linarith) (pow_le_pow_right₀ hq1Aux (by norm_num)) (by positivity)
            (by linarith)
      _ ≤ J := by linarith
  have hValueNonneg_22 : 0 ≤ S.κ := le_trans (by positivity) hL.lam.2.1
  refine ⟨fun b z j W hsize elimAux_171 => ?_, fun Λ _ z hΛ => ?_⟩
  · have hoff : (fun I : Finset (Fin Ω.r) => z + cardAux_18 (insertRangeSubmod S Q V U j₀ J t Ω).x I) =
        fun _ => z := by
      funext I
      simp [cardAux_18, insertRangeSubmod]
    have hPar_7 : LocMes W (fun _ : Finset (Fin Ω.r) => z) 0 := hoff ▸ elimAux_171
    have hj : (j : ℕ) + 1 ≤ n := j.isLt
    have ha0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) + 1 := by positivity
    have fixAux_2 : ((j : ℕ) : ℝ) + 1 ≤ Q := by exact_mod_cast hj.trans hNLeQ
    cases b with
    | false =>
      obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i ≤ Q ^ 13 + 1 ∧
          z = J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13) := hsize
      have hi' : (i : ℝ) ≤ (Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
      have hPowEqDivNonneg : J / (Q : ℝ) ^ 12 ≤ J / 100 :=
        div_le_div_of_nonneg_left hJ0Aux (by norm_num) (hq.trans (le_self_pow₀ hq1Aux (by norm_num)))
      have hPowEq_257 : J / (Q : ℝ) ^ 13 ≤ J / 100 :=
        div_le_div_of_nonneg_left hJ0Aux (by norm_num) (hq.trans (le_self_pow₀ hq1Aux (by norm_num)))
      have hIMemRange : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ J + J / (Q : ℝ) ^ 13 :=
        calc (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) := by gcongr
          _ = J + J / (Q : ℝ) ^ 13 := by field_simp
      have hi0Aux : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := by positivity
      have hxz : (expLogFinrank S V U J t).x ≤ J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13) := by
        show t ^ 2 ≤ _
        have : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
        nlinarith [sq_nonneg t]
      have hPowBound_124 : 4 * (J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13)) ≤
          (expLogFinrank S V U J t).J := by
        show _ ≤ (V : ℝ) * J
        nlinarith
      have hcard : 2 ^ G.r + Fintype.card (Finset (Fin Ω.r)) + 2 ≤ (expLogFinrank S V U J t).N := by
        show _ ≤ 2 ^ (U + 2)
        have h1 : 2 ^ G.r ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ Ω.r ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) hFinrankEq_8
        have h3 : 2 ≤ 2 ^ U :=
          le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ U))
        rw [Fintype.card_finset, Fintype.card_fin, pow_add]
        omega
      set c : ℕ := ((j : ℕ) + 1) * (30 * n * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n) with hCEqAdd
      have hS := wittVector_117 (expLogFinrank S V U J t) hL G _ hF (fun I => (Ω.mon I : A.psIdl))
        (J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13)) ⟨∅, Ω.one⟩ (fun I => Ω.le I) hcard
        hxz hPowBound_124 ((j : ℕ) + 1) hj
      unfold LiftData.CosDist at hS
      rw [singleSingleApply] at hS
      obtain ⟨y, hy1, hy2⟩ := hS W hPar_7
      have cardAux_126 : c * V * Q ^ 95 ≤ U :=
        powLeU_2 hParEq_2 hj hNLeQ (hP.par.count G.r G.r_le)
      have hcR : (c : ℝ) * V * (Q : ℝ) ^ 95 ≤ U := by exact_mod_cast cardAux_126
      have hcU : (c : ℝ) ≤ U := by
        have h1 : (1 : ℝ) ≤ V * (Q : ℝ) ^ 95 :=
          one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hq1Aux)
        have : (c : ℝ) ≤ c * V * (Q : ℝ) ^ 95 := by
          rw [mul_assoc]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1
        linarith
      have hPowEqLeTrans_12 : (n : ℝ) ^ 5 ≤ (Q : ℝ) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast hNLeQ) 5
      have hPowEqOneLePow_5 : (1 : ℝ) ≤ (Q : ℝ) ^ 5 := one_le_pow₀ hq1Aux
      have hX1 : (n : ℝ) ^ 5 * logAux_4 A.F + logFinrank_2 A.F + 2 * indicatorEq_3 A.F n ≤
          3 * (Q : ℝ) ^ 5 * (logAux_4 A.F + logFinrank_2 A.F + indicatorEq_3 A.F n) := by
        have h1 := mul_le_mul_of_nonneg_right hPowEqLeTrans_12 hdSImpl
        have h2 := le_mul_of_one_le_left hFLNePoly hPowEqOneLePow_5
        have h3 := le_mul_of_one_le_left hfg hPowEqOneLePow_5
        have h4 : 0 ≤ (Q : ℝ) ^ 5 * logAux_4 A.F := by positivity
        rw [show 3 * (Q : ℝ) ^ 5 * (logAux_4 A.F + logFinrank_2 A.F + indicatorEq_3 A.F n) =
          3 * ((Q : ℝ) ^ 5 * logAux_4 A.F) + 3 * ((Q : ℝ) ^ 5 * logFinrank_2 A.F) +
            3 * ((Q : ℝ) ^ 5 * indicatorEq_3 A.F n) by ring]
        linarith
      have hX : ((n : ℝ) ^ 5 * logAux_4 A.F + logFinrank_2 A.F + 2 * indicatorEq_3 A.F n) *
          (Q : ℝ) ^ 95 ≤ 3 * J :=
        calc ((n : ℝ) ^ 5 * logAux_4 A.F + logFinrank_2 A.F + 2 * indicatorEq_3 A.F n) * (Q : ℝ) ^ 95
            ≤ 3 * (Q : ℝ) ^ 5 * (logAux_4 A.F + logFinrank_2 A.F + indicatorEq_3 A.F n) *
              (Q : ℝ) ^ 95 := by gcongr
          _ = 3 * ((Q : ℝ) ^ 100 * (logAux_4 A.F + logFinrank_2 A.F + indicatorEq_3 A.F n)) := by
              ring
          _ ≤ 3 * J := by linarith
      refine ⟨y, arithmeticAllDegreesForm_63 hy1 ?_, ?_⟩
      · have key := powBoundAux_694 (q := Q) (u := U) (v := V) (l := (S.lam : ℝ)) (J := J)
          (κ := S.κ) (c := c) (a := ((j : ℕ) : ℝ) + 1)
          (z := J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13))
          (X := (n : ℝ) ^ 5 * logAux_4 A.F + logFinrank_2 A.F + 2 * indicatorEq_3 A.F n)
          hq extAux hcR (Nat.cast_nonneg _) (Nat.cast_nonneg _) hJ0Aux hValueNonneg_22 hL.lam.2.2 ha0 fixAux_2 hX
        rw [Nat.cast_succ]
        exact key
      · exact monoAux_23 parAux_21 lamAux_85 S hy2 (powBoundAux_555 hq1Aux hU (NNReal.coe_nonneg _) hcU)
          le_rfl (powBoundAux_875 hq1Aux hU hPowEq_237 hcU)
    | true =>
      have hz : z = t ^ 2 := hsize
      subst hz
      have hb := (cardFinset_3 _ hL).1 (t ^ 2) le_rfl (hB _ (Finset.mem_insert_self _ _)) j
      have hc := (((cardFinset_3 _ hL).2 (fun _ : Unit => t ^ 2) (fun _ _ : Unit => (1 : A.psIdl))).2 _ _ _
        hb).2.2 (fun _ : Unit => (∅ : Finset (Fin Ω.r))) (fun _ => t ^ 2)
        (fun _ : Unit => (insertRangeSubmod S Q V U j₀ J t Ω).row true) (fun _ _ _ => rfl) rfl (fun _ v => by
          simp only [natDeg, RealDep.row]
          change (∑ x : Finset (Fin Ω.r), (if x = ∅ then (1 : A.psIdl) else 0) * (v x : A.psIdl)) = _
          simp)
      obtain ⟨y, hy1, hy2⟩ := hc W hPar_7
      refine ⟨y, arithmeticAllDegreesForm_63 hy1 ?_, monoAux_23 parAux_21 lamAux_85 S hy2 ?_ le_rfl ?_⟩
      · exact powBoundAux_1232 hq1Aux extAux hVU (by linarith) hJ0Aux
          (mul_nonneg (mul_nonneg ha0 hValueNonneg_22) (sq_nonneg t))
      · exact powBoundAux_555 hq1Aux hU (NNReal.coe_nonneg _)
          (show ((1 : ℕ) : ℝ) ≤ (U : ℝ) by simpa using extAux)
      · exact powBoundAux_875 hq1Aux hU hPowEq_237 (show ((1 : ℕ) : ℝ) ≤ (U : ℝ) by simpa using extAux)
  · refine ⟨1, fun l => (Ω.hCEq (z l)).choose, one_ne_zero, ?_, fun l => ?_⟩
    · have := (cardFinset_4 (F := A.F) 0 0).2.2.2.2.2.2.1 1 J hJ0Aux (by simpa using Real.one_le_exp hJ0Aux)
      simp only [Int.cast_one] at this
      exact this
    · obtain ⟨h1, h2, h3⟩ := (Ω.hCEq (z l)).choose_spec
      refine ⟨by rw [one_mul]; exact h1, h2, fun I => (h3 I).trans ?_⟩
      gcongr
      exact hLogFinrankEqBy_3

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M45117 -/
section
section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2 MesEquiv SubmodExpCond NeZeroSubmodCond_6 SubmodDependsOnCond_2 SubmodSubgroupEquivCond_5)
open Arithmetic.E.UFRep (eNNRealId)

namespace SubmodFamCond

variable {𝒜 : Type}

def submodAux_364 [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → sm16) (t : Finset 𝒜) : 𝒜 → sm16 :=
  fun α ω => Z α ω + if α ∈ t then f (fun β => Z β ω) α else 0

theorem submodEqZ_5 [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → sm16) : submodAux_364 f Z ∅ = Z := by
  funext α ω
  simp [submodAux_364]

theorem submodEqAdd_6 [Fintype 𝒜] [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → sm16) :
    submodAux_364 f Z Finset.univ = eNNRealId (fun v => v + f v) Z := by
  funext α ω
  simp [submodAux_364, eNNRealId]

theorem submodEq_179 [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (rEqZero : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → sm16) (t : Finset 𝒜) (ω : MSS) {β : 𝒜} (hβ : β ∉ s) : submodAux_364 f Z t β ω = Z β ω := by
  simp [submodAux_364, rEqZero _ β hβ]

theorem submodEqUpdate [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hfsImpl : ∀ α, DependsOn (fun v => f v α) sᶜ) (rEqZero : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → sm16) {a : 𝒜} {t : Finset 𝒜} (ha : a ∉ t) :
    submodAux_364 f Z (insert a t) = Function.update (submodAux_364 f Z t) a
      (fun ω => submodAux_364 f Z t a ω + f (fun β => submodAux_364 f Z t β ω) a) := by
  funext α ω
  have key : f (fun β => submodAux_364 f Z t β ω) a = f (fun β => Z β ω) a :=
    hfsImpl a fun β hβ => submodEq_179 rEqZero Z t ω hβ
  by_cases h : α = a
  · subst h
    simp only [Function.update_self]
    rw [key]
    simp [submodAux_364, ha]
  · simp [submodAux_364, h]

theorem dependsOnGt_2 {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hfsImpl : ∀ α, DependsOn (fun v => f v α) sᶜ) (rEqZero : ∀ v, ∀ α ∉ s, f v α = 0) (a : 𝒜) :
    DependsOn (fun v => f v a) ({a}ᶜ : Set 𝒜) := by
  by_cases ha : a ∈ s
  · refine (hfsImpl a).mono fun β hβ => ?_
    rintro rfl
    exact hβ ha
  · intro v w _
    simp only [rEqZero v a ha, rEqZero w a ha]

/-- 用归纳法证明关于指数函数的断言。 -/
theorem submodCard_13 [Fintype 𝒜] [DecidableEq 𝒜] (hAdd : SubmodDependsOnCond_2) {Z : 𝒜 → sm16} {z : 𝒜 → ℝ} {x : ℝ}
    (hZImpl : LocMes Z z 0)
    {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hfsImpl : ∀ α, DependsOn (fun v => f v α) sᶜ) (rEqZero : ∀ v, ∀ α ∉ s, f v α = 0)
    (prodMulDistribHprod : ∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) →
      ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x))
    (t : Finset 𝒜) : LocMes (submodAux_364 f Z t) z (t.card * (2 * Real.exp (-x))) := by
  induction t using Finset.induction_on with
  | empty => simpa [submodEqZ_5] using hZImpl
  | insert a t ha ih =>
    have h := hAdd (submodAux_364 f Z t) z _ ih a (fun v => f v a)
      (dependsOnGt_2 hfsImpl rEqZero a) (Real.exp (z a - x)) fun v hvAux => prodMulDistribHprod v hvAux a
    rw [← submodEqUpdate hfsImpl rEqZero Z ha] at h
    have e : 2 * Real.exp (z a - x) / Real.exp (z a) = 2 * Real.exp (-x) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    rw [e, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem powLeExp2 {p : ℕ} (hp : 0 < p) {real18 : ℝ} (h : Real.log p ≤ real18) (n : ℕ) :
    ((p ^ n : ℕ) : ℝ) ≤ Real.exp (n * real18) := by
  have h1 : (p : ℝ) ≤ Real.exp real18 := (Real.log_le_iff_le_exp (by exact_mod_cast hp)).1 h
  rw [Real.exp_nat_mul]
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 n

/-- 以 2 * Fintype.card 𝒜 * Real.exp (L - x) 为上界。 -/
theorem expLeCard_4 [Fintype 𝒜] {z : 𝒜 → ℝ} {x L : ℝ} (hx : ∀ α, x ≤ z α) {q : ℕ}
    (hq : (q : ℝ) ≤ Real.exp L) :
    ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Fintype.card 𝒜 * Real.exp (L - x) := by
  have term : ∀ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Real.exp (L - x) := by
    intro α
    split_ifs
    · positivity
    · calc 2 * (q : ℝ) / Real.exp (z α) ≤ 2 * (q : ℝ) / Real.exp x :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos x)
              (Real.exp_le_exp.2 (hx α))
        _ ≤ 2 * Real.exp L / Real.exp x := by gcongr
        _ = 2 * Real.exp (L - x) := by rw [Real.exp_sub]; ring
  calc ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α))
      ≤ ∑ _α : 𝒜, 2 * Real.exp (L - x) := Finset.sum_le_sum fun α _ => term α
    _ = 2 * Fintype.card 𝒜 * Real.exp (L - x) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end SubmodFamCond

open SubmodFamCond in
/-- 逐步推得条件 HeightTransferCond_14。 -/
theorem arithmeticPos_3 : HeightTransferCond_14 := by
  obtain ⟨-, -, -, -, -, -, hAdd, -, -, -, -, -, -, -, hclosedAux_4, hHasDerivAtEqDifferentiableAt_2, -, -, -, -, -, -, -, -, -, -, -,
    -, -, arithmeticAux_375⟩ := Arithmetic.E.arithmeticElimInr
  intro 𝒜 _ _ Z z x hZImpl
  refine ⟨fun {A} {n} S hx => ?_, fun s f hfsImpl rEqZero prodMulDistribHprod => ?_⟩
  · intro P hP
    have hp : 0 < (P.1 : ℕ) := P.1.2.pos
    have hR := hclosedAux_4 Z z 0 hZImpl (fun _ => (P.1 : ℕ) ^ n) fun _ => Nat.one_le_pow _ _ hp
    have hR' : MesEquiv Z (fun _ => (P.1 : ℕ) ^ n) (2 * Fintype.card 𝒜 * Real.exp (n * S.real18 - x)) := by
      unfold MesEquiv at hR ⊢
      refine hR.trans ?_
      rw [zero_add]
      exact expLeCard_4 hx (powLeExp2 hp (S.hP P hP).2 n)
    exact hHasDerivAtEqDifferentiableAt_2 _ Z _ hZImpl.1 hR'
  · obtain ⟨g, hg⟩ := arithmeticAux_375 Z _ z 0 _ hZImpl (submodCard_13 hAdd hZImpl hfsImpl rEqZero prodMulDistribHprod Finset.univ)
    refine ⟨g, ?_⟩
    rw [submodEqAdd_6] at hg
    unfold saMvP at hg ⊢
    refine hg.trans (le_of_eq ?_)
    rw [Finset.card_univ]
    ring

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

section

open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits
open Arithmetic.E (castGtNeSec)
open Arithmetic.E.UFRep (eNNRealId)

namespace SubmodElimCond

private theorem expBound_125 {a b x : ℝ} (h : a + x ≤ b) :
    Real.exp a / Real.exp b ≤ Real.exp (-x) := by
  rw [← Real.exp_sub]
  exact Real.exp_le_exp.2 (by linarith)

private theorem measureEqZero_4 (z₁ : ℝ) :
    (mes4 z₁).real {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = 0 := by
  rw [mes4, unifEqNcard (Set.finite_Icc _ _)]
  have e :
      Set.Icc (-⌊Real.exp z₁⌋) ⌊Real.exp z₁⌋ ∩ {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = ∅ := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and, not_lt]
    rintro ⟨h1, h2⟩
    have h3 : |v| ≤ ⌊Real.exp z₁⌋ := abs_le.2 ⟨h1, h2⟩
    have h4 : ((|v| : ℤ) : ℝ) ≤ (⌊Real.exp z₁⌋ : ℝ) := by exact_mod_cast h3
    rw [Int.cast_abs] at h4
    exact h4.trans (Int.floor_le _)
  rw [e, Set.ncard_empty, Nat.cast_zero, zero_div]

private theorem mulLeAdd_28 (v : ℤ) {u : ℕ} (hu : 0 < u) :
    (u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + u := by
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have e := Int.mul_ediv_add_emod v u
  have tendstoGtAtTop := Int.emod_nonneg v hu'.ne'
  have r1 := Int.emod_lt_of_pos v hu'
  have e' : (u : ℝ) * ((v / (u : ℤ) : ℤ) : ℝ) = v - ((v % (u : ℤ) : ℤ) : ℝ) := by
    have : ((u : ℤ) * (v / (u : ℤ)) : ℤ) = v - v % (u : ℤ) := by omega
    exact_mod_cast this
  have submodSubsetSpan : (0 : ℝ) ≤ ((v % (u : ℤ) : ℤ) : ℝ) := by exact_mod_cast tendstoGtAtTop
  have hOfRealEqDet : ((v % (u : ℤ) : ℤ) : ℝ) < u := by exact_mod_cast r1
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), e']
  calc |(v : ℝ) - ((v % (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + |((v % (u : ℤ) : ℤ) : ℝ)| := abs_sub _ _
    _ ≤ |(v : ℝ)| + u := by rw [abs_of_nonneg submodSubsetSpan]; linarith

/-- 以 8 * Real.exp (-x) 为上界。 -/
theorem measureLeExp_11 (z z₁ x : ℝ) {u : ℕ} (hu : 0 < u) (hx : 0 ≤ x) (h₁ : Real.log u + x ≤ z₁)
    (h₂ : z₁ + x ≤ z) :
    fderivEqAdd (((mes4 z₁).prod (mes4 (z - Real.log u))).map fun c => c.1 + (u : ℤ) * c.2) (mes4 z) ≤
      8 * Real.exp (-x) := by
  set p := mes4 (z - Real.log u)
  set q := mes4 z₁ with hq
  have hu1 : 1 ≤ u := hu
  have hSpecEqFromSpec : (0 : ℝ) < u := by exact_mod_cast hu
  have hres := isProbMeasMeas (u := u) (by exact_mod_cast hu1)
  set sh : ℤ × ℤ → ℤ × ℤ := fun c => (c.1 + c.2 / (u : ℤ), c.2) with hsh
  set fractionMap : ℤ × ℤ → ℤ × ℤ := fun c => (c.1, c.2 % (u : ℤ)) with hrd
  set cbA : ℤ × ℤ → ℤ := fun c => (u : ℤ) * c.1 + c.2 with hcb
  have hcomp : ((fun c : ℤ × ℤ => c.1 + (u : ℤ) * c.2) ∘ Prod.swap) = cbA ∘ fractionMap ∘ sh := by
    funext c
    simp only [Function.comp, Prod.fst_swap, Prod.snd_swap, hcb, hrd, hsh]
    have := Int.mul_ediv_add_emod c.2 u
    linear_combination (-1 : ℤ) * this
  have hswap :
      (q.prod p).map (fun c => c.1 + (u : ℤ) * c.2) = ((p.prod q).map (fractionMap ∘ sh)).map cbA := by
    rw [← Measure.prod_swap, Measure.map_map Measurable.of_discrete measurable_swap, hcomp,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hu_le : (u : ℝ) ≤ Real.exp z₁ := by
    rw [← Real.exp_log hSpecEqFromSpec]
    exact Real.exp_le_exp.2 (by linarith)
  have hE1 : Real.exp z₁ / Real.exp z ≤ Real.exp (-x) := expBound_125 h₂
  have hE2Aux : (u : ℝ) / Real.exp z₁ ≤ Real.exp (-x) := by
    rw [← Real.exp_log hSpecEqFromSpec]
    exact expBound_125 h₁
  have hMap_3 : (u : ℝ) / Real.exp z ≤ Real.exp (-x) :=
    (div_le_div_of_nonneg_right hu_le (Real.exp_pos z).le).trans hE1
  have hexpAux : Real.exp (z - Real.log u) = Real.exp z / u := by
    rw [Real.exp_sub, Real.exp_log hSpecEqFromSpec]
  have hA : fderivEqAdd ((p.prod q).map sh) (p.prod q) ≤ 4 * Real.exp (-x) := by
    have h := prodLeReal p p q (fun v y => y + v / (u : ℤ)) {v : ℤ | Real.exp z₁ < |(v : ℝ)|}
      (ε := 4 * Real.exp (-x)) (by positivity) fun v hvAux => ?_
    · rw [hq, measureEqZero_4, add_zero] at h
      exact h
    · simp only [Set.mem_ofPred_eq, not_lt] at hvAux
      refine (mesLeExp2 _ _).trans ?_
      rw [hexpAux, div_div_eq_mul_div, mul_assoc, mul_comm (|_|) (u : ℝ)]
      have hm := mulLeAdd_28 v hu
      calc 2 * ((u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)|) / Real.exp z ≤
            2 * (Real.exp z₁ + Real.exp z₁) / Real.exp z := by
            gcongr
            linarith
        _ = 4 * (Real.exp z₁ / Real.exp z) := by ring
        _ ≤ 4 * Real.exp (-x) := by gcongr
  have hProdEq_9 : (p.prod q).map fractionMap = p.prod (q.map fun y => y % (u : ℤ)) := by
    have e := Measure.map_prod_map p q measurable_id
      (Measurable.of_discrete (f := fun y : ℤ => y % (u : ℤ)))
    rw [Measure.map_id] at e
    rw [e]
    rfl
  have hB :
      fderivEqAdd ((p.prod q).map (fractionMap ∘ sh)) (p.prod (q.map fun y => y % (u : ℤ))) ≤ 4 * Real.exp (-x) := by
    rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, ← hProdEq_9]
    exact (ciSupLeApplyLe _ _ fractionMap).trans hA
  have := isProbabilityMeasureMeasure_2 z hu1
  have hC : fderivEqAdd (p.prod (q.map fun y => y % (u : ℤ))) (mesAux10 z u) ≤ 2 * Real.exp (-x) := by
    refine (prodLeAdd _ _ _ _).trans ?_
    rw [valEqZero39, zero_add]
    refine (mesLeExp z₁ hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  have hD : fderivEqAdd ((mesAux10 z u).map cbA) (mes4 z) ≤ 2 * Real.exp (-x) := by
    refine (recombinedLawBound z hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  rw [hswap]
  have hBC := (ciSupLeApplyLe _ _ cbA).trans ((addBd17 _ _ _).trans (add_le_add hB hC))
  have := addBd17 (((p.prod q).map (fractionMap ∘ sh)).map cbA) ((mesAux10 z u).map cbA) (mes4 z)
  linarith

/-- 逐点验证对数的等式。 -/
theorem measureEq_39 {𝒜 : Type} [Fintype 𝒜] (z z₁ : 𝒜 → ℝ) (u : ℕ) :
    (Measure.pi fun i => mes4 (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
        (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) =
      Measure.pi fun α => ((mes4 (z₁ α)).prod (mes4 (z α - Real.log u))).map
        fun c => c.1 + (u : ℤ) * c.2 := by
  have e1 : (Measure.pi fun i => mes4 (Sum.elim z₁ (fun α => z α - Real.log u) i)) =
      ((Measure.pi fun α => mes4 (z₁ α)).prod
        (Measure.pi fun α => mes4 (z α - Real.log u))).map fun c => Sum.elim c.1 c.2 := by
    rw [ArHeights6.mesId15]
    congr 1
    funext i
    cases i <;> rfl
  have e2 := (measurePreserving_arrowProdEquivProdArrow ℤ ℤ 𝒜 (fun α => mes4 (z₁ α))
    (fun α => mes4 (z α - Real.log u))).map_eq
  have e3A := Measure.pi_map_pi (μ := fun α => (mes4 (z₁ α)).prod (mes4 (z α - Real.log u)))
    (f := fun _ (c : ℤ × ℤ) => c.1 + (u : ℤ) * c.2) fun _ => Measurable.of_discrete.aemeasurable
  rw [e1, ← e2, Measure.map_map Measurable.of_discrete (MeasurableEquiv.measurable _),
    Measure.map_map Measurable.of_discrete
      (Measurable.of_discrete.comp (MeasurableEquiv.measurable _)), ← e3A]
  rfl

end SubmodElimCond

open SubmodElimCond in
/-- 逐步推得条件 HeightTransferCond_15。 -/
theorem isProbabilityMeasureUnfold : HeightTransferCond_15 := by
  intro 𝒜 _ _ Z z z₁ u x hu hx hc hz
  have : IsProbabilityMeasure (castGtNeSec Z) := by
    unfold castGtNeSec
    infer_instance
  refine ⟨fun α => ((hc.1 (.inl α)).evalEqZero (hc.1 (.inr α))).comp fun c => c.1 + (u : ℤ) * c.2, ?_⟩
  have hPowEqMatrix : castGtNeSec (eNNRealId (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) Z) =
      (castGtNeSec Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α) := by
    unfold castGtNeSec
    rw [Measure.map_map Measurable.of_discrete (msGt2 hc.1)]
    rfl
  have h0 := (ciSupLeApplyLe _ _ fun (v : 𝒜 ⊕ 𝒜 → ℤ) α => v (.inl α) + (u : ℤ) * v (.inr α)).trans hc.2
  have h1 := (mesLeSum _ (fun α => mes4 (z α))).trans
    (Finset.sum_le_sum fun α _ => measureLeExp_11 (z α) (z₁ α) x hu hx (hz α).1 (hz α).2)
  rw [← measureEq_39] at h1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  rw [hPowEqMatrix]
  have h2 := addBd17 ((castGtNeSec Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α))
    ((Measure.pi fun i => mes4 (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
      fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) (Measure.pi fun α => mes4 (z α))
  have h3 : (0 : ℝ) ≤ Fintype.card 𝒜 * Real.exp (-x) := by positivity
  nlinarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 ZMod2)

namespace SubmodCardCond_7

variable {A : SmMask} {n : ℕ} (S : SubRead A n)

theorem valNonneg22 : 0 ≤ S.lamBinEnt := by
  have := S.bGt.nonneg
  unfold SubRead.lamBinEnt
  positivity

theorem contSmul {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {P : A.PrA}
    (hP : P ∈ S.W) (Z : 𝒜 → sm16) {w : σ → 𝒜 → A.psIdl} (hw : MatrixCond_2 P w) (p : ℝ) :
    S.MatrixCondZModCond P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have hptAux : S.mvPEqEval w 0 P E = 0 := by
    have h := (S.cont P hP).matNeZero.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
    rw [zero_smul, zero_smul'] at h
    exact h
  have hred : A.reduceFil P 0 = 0 := by
    have h := A.resE P 0 0
    rwa [zero_smul', zero_smul'] at h
  rw [hptAux, hred, dist_self]

end SubmodCardCond_7

open SubmodCardCond_7 in
/-- 用归纳法证明条件 HeightTransferCond_9。 -/
theorem hgoodHterm : HeightTransferCond_9 := by
  intro parAux_21 hTr _ lamAux_85 A n S 𝒜 σ _ _ _ _ ι _ Z w a y R D e p m hy hR hD hgood
  classical
  have hK := parAux_21 S
  have htermA : ∀ i, 0 ≤ D i + S.lamBinEnt := fun i =>
    (add_nonneg) ((A.valNonneg4 (hy i).1).trans (hy i).2.2) (valNonneg22 S)
  have hsub : ∀ s : Finset ι, ∑ i ∈ s, (D i + S.lamBinEnt) ≤ S.TrdegOverCondition := fun s =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => htermA i).trans hD
  have key : ∀ s : Finset ι, ∃ x, A.FamInter (s.card * R) (∑ i ∈ s, (D i + S.lamBinEnt)) x ∧
      S.EvalGtNcard (m + s.card * S.lamBinEntropy_2) fun P => (MatrixCond_2 P w ∧ ∀ i, S.MatrixCondZModCond P Z w (a i) (y i) (e i) p) ∧
        S.MatrixCondZModCond P Z w (∑ i ∈ s, a i) x (∑ i ∈ s, (e i + S.algIndepEqZero)) p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ⟨SmMask.IsFinGenerated.aevalIff, by simpa using BinFm.IntStep.aevalIff, by simp [A.depEqOne]⟩, ?_⟩
      refine hK.mono hgood (by simp) fun P hP hq => ⟨hq, ?_⟩
      simpa using contSmul S hP Z hq.1 p
    | @insert j s hj ih =>
      obtain ⟨x, ⟨fx, lx, derivationRatFunc_2⟩, hx⟩ := ih
      have hcard : s.card * R ≤ S.ratFuncSubmodule :=
        (Nat.mul_le_mul_right R (Finset.card_le_univ s)).trans hR
      have hMonoEq_32 : S.SmH x := ⟨fx, lx.mono hcard, derivationRatFunc_2.trans (hsub s)⟩
      have honeA : R ≤ S.ratFuncSubmodule :=
        (Nat.le_mul_of_pos_left R (Fintype.card_pos_iff.2 ⟨j⟩)).trans hR
      have hMonoEq_27 : S.SmH (y j) := ⟨(hy j).1, (hy j).2.1.mono honeA,
        (hy j).2.2.trans ((le_add_of_nonneg_right (valNonneg22 S)).trans
          ((Finset.single_le_sum (fun i _ => htermA i) (Finset.mem_univ j)).trans (hsub _)))⟩
      obtain ⟨hZeroSmul, -, htrAux⟩ := hTr S x (y j) hMonoEq_32 hMonoEq_27
      refine ⟨(APF.RMA.box x (y j)), ⟨fx.box (hy j).1, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hj, Nat.succ_mul]
        exact lx.box (hy j).2.1
      · rw [Finset.sum_insert hj]
        linarith [(hy j).2.2]
      · refine hK.mono (hK.and hx htrAux) ?_ fun P hP hq => ⟨hq.1.1, ?_⟩
        · rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        have h := (lamAux_85 S P Z w _ x _ p hP hq.1.2).box (a j) (y j) (e j) S.algIndepEqZero (hq.1.1.2 j) hq.2.2.1
        rw [Finset.sum_insert hj, Finset.sum_insert hj, add_comm (a j)]
        convert h using 1
        ring
  obtain ⟨x, hx, hrep⟩ := key Finset.univ
  rw [Finset.card_univ] at hx hrep
  exact ⟨x, hx, hK.mono hrep le_rfl fun _ _ hq => hq.2⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA NumberField modularCard

private theorem subLeAdd_11 (hF : NumFieldExpCond_2) {F : Type} [Field F] [NumberField F]
    (s : 𝓞 F) {N : ℤ} {H : ℕ} (hN : |N| ≤ H) : varLocalHeight (s - (N : 𝓞 F)) ≤ varLocalHeight s + H + 1 := by
  obtain ⟨-, -, -, -, hneg, -, hint, -⟩ := hF (N : 𝓞 F) s
  obtain ⟨-, -, -, haddAux, -⟩ := hF s (-(N : 𝓞 F))
  have real33 : |(N : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hN
  have hexpAux : (H : ℝ) ≤ Real.exp H := by linarith [Real.add_one_le_exp (H : ℝ)]
  have hN' := hint N H (Nat.cast_nonneg H) (real33.trans hexpAux)
  rw [sub_eq_add_neg]
  linarith

private theorem aEqB_48 {p H : ℕ} {a b : ℤ} (hp : 2 * H < p) (ha : |a| ≤ H)
    (hb : |b| ≤ H) (e : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hd : (p : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨b1A, b2A⟩ := abs_le.1 hb
  have hlt : |b - a| < (p : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
  exact (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm

/-- 逐步推得条件 HeightTransferCond_12。 -/
theorem bGtRed : HeightTransferCond_12 := by
  intro hM hF A n S k R H N z C s X T hs hH hX hT
  have L := hM S
  obtain ⟨f, g, hfg, hg, hred⟩ := S.bGt.evalEqMap.red C
  have hValueEqZero_15 : (0 : ℝ) ≤ 2 * (k * R) := by positivity
  have hg' : PrimePadicValNatCond g (2 * (k * R) * X) :=
    ⟨hg.1, fun t => (hg.2 t).trans (mul_le_mul_of_nonneg_left hX hValueEqZero_15)⟩
  have m1 := L.hMulGt hfg hg' S.hValuePos_2
  have diffExp : ∀ v, logNorm (s - (N v : A.psIdl)) ≤ T := fun v =>
    (hF (s - (N v : A.psIdl)) 0).2.1.trans ((subLeAdd_11 hF s (C.le v)).trans hT)
  have prodEqMul := L.all Finset.univ (2 * T) (fun v P => IsUnit (P.2 (s - (N v : A.psIdl))))
    fun v _ => L.unit _ T (sub_ne_zero.2 (hs v)) (diffExp v)
  have maxLeMaxRightMap : S.EvalGtNcard 0 fun P : A.PrA => Function.Injective fun v => (N v : ZMod P.1) :=
    L.of_forall fun P hP v w e =>
      C.inj (aEqB_48 (hH.trans_le (S.hP P hP).1) (C.le v) (C.le w) e)
  refine L.mono (L.and (L.and maxLeMaxRightMap prodEqMul) m1) ?_ ?_
  · simp only [Finset.card_univ, Fintype.card_fin]
    exact le_of_eq (by ring)
  · rintro P hP ⟨⟨hinj, hunit⟩, hfP⟩
    have hu : ∀ v, IsUnit (P.2 s - (N v : WittVectorSubfieldCarrier P.1)) := fun v => by
      simpa only [map_sub, map_intCast] using hunit v (Finset.mem_univ v)
    refine ⟨hinj, hu, Real.le_sqrt_of_sq_le ?_⟩
    calc _ ≤ 4 * (k * R) * f P := hred P s (hH.trans_le (S.hP P hP).1) hu
      _ ≤ 4 * (k * R) * S.η := mul_le_mul_of_nonneg_left hfP (by positivity)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end
end

/- P.M20667 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA StrongSwapTheory

section Pair
variable {A : SmMask} {n : ℕ} {S : SubRead A n} {P : A.PrA} {𝒜 σ B : Type} [Fintype 𝒜]
  [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] [Fintype B] {w : σ → 𝒜 → A.psIdl} {E : FilterPrimesPrimes A n P 𝒜}
  {top bot : B → σ} {o : σ → ℕ}

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem InjectiveElimCond.injectiveTop_2 (ackGt_2 : InjectiveElimCond top bot o) : Function.Injective top :=
  fun β β' e => Sum.inl_injective (ackGt_2.1 (a₁ := .inl β) (a₂ := .inl β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem InjectiveElimCond.injectiveBot (ackGt_2 : InjectiveElimCond top bot o) : Function.Injective bot :=
  fun β β' e => Sum.inr_injective (ackGt_2.1 (a₁ := .inr β) (a₂ := .inr β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem InjectiveElimCond.topNeBot (ackGt_2 : InjectiveElimCond top bot o) (β β' : B) : top β ≠ bot β' :=
  fun e => Sum.inl_ne_inr (ackGt_2.1 (a₁ := .inl β) (a₂ := .inr β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem InjectiveElimCond.involutiveExtendTop_2 (ackGt_2 : InjectiveElimCond top bot o) :
    Function.Involutive (extendTop top bot) :=
  involutiveExtendTop ackGt_2.injectiveTop_2 ackGt_2.injectiveBot ackGt_2.topNeBot

omit [DecidableEq σ] in
/-- 分情况证明左端表达式等于 ∑ α, o α。 -/
private theorem minEqSum_2 (ackGt_2 : InjectiveElimCond top bot o) :
    ∑ α, min (o α) (o (extendTop top bot α)) + univFilter_9 top o = ∑ α, o α := by
  classical
  have ht := ackGt_2.injectiveTop_2
  have key : ∀ α, min (o α) (o (extendTop top bot α)) +
      ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = o α := by
    intro α
    by_cases h : ∃ β, top β = α
    · obtain ⟨β, rfl⟩ := h
      rw [extendTopEqBot ht, ackGt_2.2 β,
        Finset.sum_eq_single β (fun β' _ h' => by simp [ht.ne h']) (by simp)]
      simp only [true_and]
      split_ifs <;> omega
    by_cases h' : ∃ β, bot β = α
    · obtain ⟨β, rfl⟩ := h'
      rw [extendTopEqTop ackGt_2.injectiveBot ackGt_2.topNeBot, ackGt_2.2 β,
        Finset.sum_eq_zero (fun β' _ => by simp [ackGt_2.topNeBot β' β])]
      omega
    simp only [not_exists] at h h'
    rw [extendTopEq h h', Finset.sum_eq_zero (fun β _ => by simp [h β])]
    simp
  have count : ∑ α, ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = univFilter_9 top o := by
    rw [Finset.sum_comm, univFilter_9, Finset.card_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_eq_single (top β) (fun α _ h => by simp [Ne.symm h]) (by simp)]
    simp
  rw [← count, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => key α

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem subMembershipBound_9 (ackGt_2 : InjectiveElimCond top bot o)
    (hlev : ∀ α l, subMemL (fun j : Fin n => cardIffValEq o (α, j)) l = if l < o α then 1 else 0) (β : B)
    (l : ℕ) :
    subMemL (fun j : Fin n => cardIffValEq o (bot β, j)) l ≤
      subMemL (fun j : Fin n => cardIffValEq o (top β, j)) l := by
  rw [hlev, hlev, ackGt_2.2 β]
  split_ifs <;> first | exact le_rfl | exact zero_le_one | omega

private theorem addEq_547 (S : SubRead A n) (f g h : σ × Fin n → ℝ) :
    singleLe S f (fun q => g q + h q) = singleLe S f g + singleLe S f h := by
  simp only [singleLe, mul_add, Finset.sum_add_distrib]

private theorem addEq_589 (S : SubRead A n) (f g h : σ × Fin n → ℝ) :
    singleLe S (fun q => f q + g q) h = singleLe S f h + singleLe S g h := by
  simp only [singleLe, add_mul, Finset.sum_add_distrib]

omit [Fintype B] in
private theorem powEq_398 (order : RankInjOnCond) (S : SubRead A n) (ho : ∀ α, o α ≤ n) :
    singleLe S (fun q => (cardIffValEq o q : ℝ)) (fun q => (cardIffValEq o q : ℝ)) = valLtOne S (cardIffValEq o) 0 ^ 2 := by
  rw [(order S o ho).2.2.2.1 o ho, (order S o ho).1]
  simp

private theorem extendTopEqTop_2 (order : RankInjOnCond) (S : SubRead A n) (ackGt_2 : InjectiveElimCond top bot o)
    (ho : ∀ α, o α ≤ n) :
    singleLe S (fun q => (cardIffValEq o q : ℝ)) (fun q => (cardIffValEq (o ∘ extendTop top bot) q : ℝ)) =
      valLtOne S (cardIffValEq o) 0 ^ 2 - univFilter_9 top o * S.κ := by
  rw [(order S o ho).2.2.2.1 (o ∘ extendTop top bot) (fun α => ho _), (order S o ho).1,
    ← minEqSum_2 ackGt_2]
  push_cast
  simp only [Function.comp_apply]
  ring

private theorem extendTopEqTop_3 (order : RankInjOnCond) (S : SubRead A n) (ackGt_2 : InjectiveElimCond top bot o)
    (ho : ∀ α, o α ≤ n) :
    singleLe S (fun q => (cardIffValEq (o ∘ extendTop top bot) q : ℝ)) (fun q => (cardIffValEq o q : ℝ)) =
      valLtOne S (cardIffValEq o) 0 ^ 2 - univFilter_9 top o * S.κ := by
  rw [(order S (o ∘ extendTop top bot) (fun α => ho _)).2.2.2.1 o ho, (order S o ho).1,
    ← minEqSum_2 ackGt_2]
  push_cast
  simp only [Function.comp_apply, min_comm]
  ring

omit [Fintype B] in
private theorem extendTopEqPow (order : RankInjOnCond) (S : SubRead A n) (ackGt_2 : InjectiveElimCond top bot o)
    (ho : ∀ α, o α ≤ n) :
    singleLe S (fun q => (cardIffValEq (o ∘ extendTop top bot) q : ℝ))
      (fun q => (cardIffValEq (o ∘ extendTop top bot) q : ℝ)) = valLtOne S (cardIffValEq o) 0 ^ 2 := by
  rw [(order S (o ∘ extendTop top bot) (fun α => ho _)).2.2.2.1 (o ∘ extendTop top bot)
    (fun α => ho _), (order S o ho).1]
  simp only [Function.comp_apply, min_self]
  congr 1
  exact_mod_cast Equiv.sum_comp (ackGt_2.involutiveExtendTop_2.toPerm _) o

variable (point : TypCond_2) (order : RankInjOnCond) (hP : P ∈ S.W) (valE2 : LocU fun ω α => E α ω)
  (ackGt_2 : InjectiveElimCond top bot o) (ho : ∀ α, o α ≤ n)

omit [Fintype σ] in
include point hP valE2 ackGt_2 in
private theorem topBot_4 [Finite σ] (frame : MatrixCond_2 P w) (t : A.psIdl) :
    MatrixCond_2 P (matrixAux_31 top bot (fun _ => t) w) :=
  have := Fintype.ofFinite σ
  ((point S P w E hP frame valE2).mvPDvdEval top bot (fun _ => t)
    ⟨ackGt_2.injectiveTop_2, ackGt_2.topNeBot⟩).1

include point order hP valE2 ackGt_2 ho in
private theorem botTopEq_5 (frame : MatrixCond_2 P w) (x y : A.psIdl)
    (hd : IsUnit (P.2 (y - x))) :
    MatrixCond_2 P (botTop top bot x y w) ∧ S.mvPEqEval (matrixAux_31 top bot (fun _ => x) w) (cardIffValEq o) P E =
      S.mvPEqEval (botTop top bot x y w) (cardIffValEq o) P E := by
  have f1 := topBot_4 point hP valE2 ackGt_2 frame x
  have hu := isUnitExtendBot P ackGt_2.injectiveBot hd
  have f2 := isUnitCoeff_2 P f1 hu
  obtain ⟨f3A, e3A⟩ := (point S P _ E hP f2 valE2).mvPDvdEval bot top (fun _ => 1)
    ⟨ackGt_2.injectiveBot, fun β β' e => ackGt_2.topNeBot β' β e.symm⟩
  refine ⟨f3A, ?_⟩
  rw [botTop, e3A _ fun β => .inr (subMembershipBound_9 ackGt_2 (order S o ho).2.2.1 β),
    contUnitEq S hP valE2 f1 hu]

include point hP valE2 ackGt_2 in
private theorem botTopEq_4 (x y : A.psIdl) (f : MatrixCond_2 P (botTop top bot x y w)) :
    S.mvPEqEval (botTop top bot y x w) (cardIffValEq o) P E =
      S.mvPEqEval (botTop top bot x y w) (cardIffValEq (o ∘ extendTop top bot)) P E := by
  have inv := ackGt_2.involutiveExtendTop_2
  obtain ⟨-, e⟩ := (point S P _ E hP f valE2).sub (extendTop top bot)
    (cardIffValEq (o ∘ extendTop top bot))
    (cardIffValEq o) inv.injective (fun β j => by simp [cardIffValEq, inv β])
    (fun q hq => absurd ⟨extendTop top bot q.1, inv q.1⟩ hq)
  rw [e, botTopEq_2 ackGt_2.injectiveTop_2 ackGt_2.injectiveBot ackGt_2.topNeBot]

include point order hP valE2 ackGt_2 ho in
private theorem matrixEqTop_5 (frame : MatrixCond_2 P w) (x y : A.psIdl) (hd : IsUnit (P.2 (y - x))) :
    cPair (S.mvPEqEval (matrixAux_31 top bot (fun _ => x) w) (cardIffValEq o) P E)
      (S.mvPEqEval (matrixAux_31 top bot (fun _ => y) w) (cardIffValEq o) P E) =
      valLtOne S (cardIffValEq o) 0 ^ 2 - univFilter_9 top o * S.κ := by
  obtain ⟨f, ex⟩ := botTopEq_5 point order hP valE2 ackGt_2 ho frame x y hd
  obtain ⟨-, eyA⟩ := botTopEq_5 point order hP valE2 ackGt_2 ho frame y x
    (by rw [← neg_sub, map_neg]; exact hd.neg)
  rw [ex, eyA, botTopEq_4 point hP valE2 ackGt_2 x y f,
    ((point S P _ E hP f valE2).metric _ _).2.2.2, extendTopEqTop_2 order S ackGt_2 ho]

include point hP valE2 ackGt_2 in
/-- 逐点验证和的等式。 -/
private theorem botTopEq_3 (x y s : A.psIdl) (hd : IsUnit (P.2 (y - x)))
    (he : IsUnit (P.2 (s - x)))
    (f : MatrixCond_2 P (botTop top bot x y w)) (f' : MatrixCond_2 P (botTop top bot x s w)) :
    S.mvPEqEval (botTop top bot x y w) (cardIffValEq o + cardIffValEq (o ∘ extendTop top bot)) P E =
      S.mvPEqEval (botTop top bot x s w) (cardIffValEq o + cardIffValEq (o ∘ extendTop top bot)) P E := by
  have ht := ackGt_2.injectiveTop_2
  have hb := ackGt_2.injectiveBot
  have disjointSpan := ackGt_2.topNeBot
  have hu := isUnitExtendBot P hb he
  have f2 := isUnitCoeff_2 P f hu
  have sym : ∀ β,
      (fun j : Fin n => (cardIffValEq o + cardIffValEq (o ∘ extendTop top bot) : σ × Fin n → ℝ≥0) (bot β, j)) =
      fun j : Fin n => (cardIffValEq o + cardIffValEq (o ∘ extendTop top bot) : σ × Fin n → ℝ≥0) (top β, j) :=
    fun β => by
    funext j
    simp only [Pi.add_apply, cardIffValEq, Function.comp_apply, extendTopEqBot ht, extendTopEqTop hb disjointSpan]
    exact add_comm _ _
  obtain ⟨-, e3A⟩ := (point S P _ E hP f2 valE2).mvPDvdEval bot top (fun _ => (y - x) - (s - x))
    ⟨hb, fun β β' e => disjointSpan β' β e.symm⟩
  have key : matrixAux_31 bot top (fun _ => (y - x) - (s - x))
      (submodEqCard (extendBot bot (s - x)) (botTop top bot x y w)) =
      submodEqCard (extendBot bot (y - x)) (botTop top bot x s w) := by
    refine fEqG_17 (top := top) (bot := bot) (fun β => funext fun l => ?_)
      (fun β => funext fun l => ?_) (fun α h h' => funext fun l => ?_)
    · rw [topEq_33 _ _ _ (fun β' => (disjointSpan β β').symm)]
      simp only [submodEqCard, extendBotEqOne _ (fun β' => (disjointSpan β β').symm),
        botTopEqTop ht disjointSpan]
    · rw [topEq_36 hb]
      simp only [submodEqCard, extendBotEqD hb, extendBotEqOne _ (fun β' => (disjointSpan β β').symm),
        botTopEqTop ht disjointSpan, botTopEqTop_2 ht hb disjointSpan]
      ring
    · rw [topEq_33 _ _ _ h']
      simp only [submodEqCard, extendBotEqOne _ h', botTopEq _ _ _ h h']
  rw [← contUnitEq S hP valE2 f hu, ← e3A _ fun β => .inr fun l => (congrArg (subMemL · l) (sym β)).le,
    key, contUnitEq S hP valE2 f' (isUnitExtendBot P hb hd)]

include point order hP valE2 ackGt_2 ho in
/-- 改写后证明极化配对的比较关系。 -/
private theorem distLeMatrix_13 (frame : MatrixCond_2 P w) (k Q : ℕ) (N : Fin k → ℤ)
    (u : Fin k → (A.rkBd P).M.F) (s : A.psIdl) (t : WittVectorSubfieldCarrier P.1) (hQ : IsUnit (Q : WittVectorSubfieldCarrier P.1))
    (htsAux : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : WittVectorSubfieldCarrier P.1))) :
    ∑ v, valLtOne S (cardIffValEq o) 0 * (valLtOne S (cardIffValEq o) 0 -
        dist (u v) (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValEq o) P E)) -
      univFilter_9 top o * S.κ ≤
      cPair (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) u (onePointSubfield_2 t))
        (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValEq o) P E) := by
  have hQ' : IsUnit (P.2 (Q : A.psIdl)) := by rwa [map_natCast]
  have hq := isUnitExtendBot P ackGt_2.injectiveBot hQ'
  have ptsImage := isUnitCoeff_2 P frame hq
  have node : ∀ (c : A.psIdl) (t' : WittVectorSubfieldCarrier P.1), P.2 (Q : A.psIdl) * t' = P.2 c →
      S.ξ P.1 E (matrixAux_83 top bot t'
        (Matrix.of fun α l => P.2 (submodEqCard (extendBot bot (Q : A.psIdl)) w α l)))
        (cardIffValEq o) = S.mvPEqEval (matrixAux_31 top bot (fun _ => c) w) (cardIffValEq o) P E := fun c t' h => by
    rw [matrixEq_499 P ackGt_2.injectiveBot ackGt_2.topNeBot w _ c t' h]
    exact contUnitEq S hP valE2 (topBot_4 point hP valE2 ackGt_2 frame c) hq _
  have elimNode : ∀ v, S.ξ P.1 E (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier P.1)
      (Matrix.of fun α l => P.2 (submodEqCard (extendBot bot (Q : A.psIdl)) w α l))) (cardIffValEq o) =
      S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValEq o) P E := fun v =>
    node _ _ (by rw [map_mul, map_intCast, map_natCast, mul_comm])
  have hs := node s t (by rw [map_natCast]; exact htsAux)
  have h0 : RMA.radius
      (S.ξ P.1 E (Matrix.of fun α l => P.2 (submodEqCard (extendBot bot (Q : A.psIdl)) w α l))
      (cardIffValEq o)) = valLtOne S (cardIffValEq o) 0 := by
    rw [← ((point S P w E hP frame valE2).metric (cardIffValEq o) (cardIffValEq o)).2.1]
    exact congrArg RMA.radius (contUnitEq S hP valE2 frame hq _)
  have facts := (order S o ho).2.2.2.2 top bot ackGt_2
  have law := (S.cont P hP).evalEqMap E _ (cardIffValEq o) top bot k N u t valE2 ptsImage ackGt_2.1 facts.1 hN hu
  beta_reduce at law
  rw [hs, facts.2] at law
  simpa only [elimNode, h0] using law

include point order hP valE2 ackGt_2 ho in
/-- 以 √(2 * (univFilter_9 top o * S.κ)) 为上界。 -/
private theorem distLeTop (frame : MatrixCond_2 P w) (k Q : ℕ) (N : Fin (k + 2) → ℤ)
    (c : Fin (k + 2) → ℝ≥0) (s : A.psIdl) (t : WittVectorSubfieldCarrier P.1) (hQ : IsUnit (Q : WittVectorSubfieldCarrier P.1))
    (htsAux : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : WittVectorSubfieldCarrier P.1))) (c0 : c 0 = 1) (c1 : c 1 = 1) (cardLeM : ∀ v, c v ≤ 1) :
    dist (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1))
        (fun v => c v • S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValEq o) P E)
        (onePointSubfield_2 t))
      ((∑ v, c v) • S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValEq o) P E) ≤
      √(2 * (univFilter_9 top o * S.κ)) := by
  have hr : ∀ x : A.psIdl, RMA.radius (S.mvPEqEval (matrixAux_31 top bot (fun _ => x) w) (cardIffValEq o) P E) =
      valLtOne S (cardIffValEq o) 0 := fun x =>
    ((point S P _ E hP (topBot_4 point hP valE2 ackGt_2 frame x) valE2).metric (cardIffValEq o)
      (cardIffValEq o)).2.1
  have hc := distLeMatrix_13 point order hP valE2 ackGt_2 ho frame (k + 2) Q N
    (fun v => c v • S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValEq o) P E) s t hQ htsAux
    hN hu
  simp only [distEqMul_4 (cardLeM _), hr] at hc
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, c0, c1]
    ring
  have hMinEqCard : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  have hPolyMembership : (((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2) *
      RMA.radius (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValEq o) P E) ^ 2 -
      univFilter_9 top o * S.κ ≤
      cPair (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1))
        (fun v => c v • S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValEq o) P E)
        (onePointSubfield_2 t)) (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValEq o) P E) := by
    have e : ∑ v, valLtOne S (cardIffValEq o) 0 * (valLtOne S (cardIffValEq o) 0 - (1 - (c v : ℝ)) * valLtOne S (cardIffValEq o) 0) =
        (∑ v, (c v : ℝ)) * valLtOne S (cardIffValEq o) 0 ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e, hMinEqCard] at hc
    rw [hr]
    exact hc
  have hNeA : (N 1 : ZMod P.1) ≠ (N 0 : ZMod P.1) := fun e => by
    have := congrArg Fin.val (hN e)
    simp at this
  have hmapAux : ∀ v, P.2 ((N v : A.psIdl) * Q) = (Q : WittVectorSubfieldCarrier P.1) * (N v : WittVectorSubfieldCarrier P.1) := fun v => by
    rw [map_mul, map_intCast, map_natCast, mul_comm]
  have hxy : IsUnit (P.2 ((N 1 : A.psIdl) * Q - (N 0 : A.psIdl) * Q)) := by
    rw [map_sub, hmapAux, hmapAux, ← mul_sub]
    exact hQ.mul (isUnitAux_20 hNeA)
  have hyx : IsUnit (P.2 ((N 0 : A.psIdl) * Q - (N 1 : A.psIdl) * Q)) := by
    rw [← neg_sub, map_neg]
    exact hxy.neg
  have hxs : IsUnit (P.2 (s - (N 0 : A.psIdl) * Q)) := by
    rw [map_sub, hmapAux, ← htsAux, ← mul_sub]
    exact hQ.mul (hu 0)
  have hsx : IsUnit (P.2 ((N 0 : A.psIdl) * Q - s)) := by
    rw [← neg_sub, map_neg]
    exact hxs.neg
  have hspecHineq := distLeSucc (A.rkBd P) k N
    (fun v => c v • S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValEq o) P E) t hN
  simp only [c0, c1, one_smul, val3, hr] at hspecHineq
  rw [← Finset.sum_mul] at hspecHineq
  obtain ⟨fxy, hSubNeSubNeZero_7⟩ := botTopEq_5 point order hP valE2 ackGt_2 ho frame _ _ hxy
  obtain ⟨-, hSubNeSubNeZero_8⟩ := botTopEq_5 point order hP valE2 ackGt_2 ho frame _ _ hyx
  obtain ⟨lieSubalgebra, -⟩ := botTopEq_5 point order hP valE2 ackGt_2 ho frame _ _ hxs
  obtain ⟨-, hPointOrder⟩ := botTopEq_5 point order hP valE2 ackGt_2 ho frame _ _ hsx
  have hV : (APF.RMA.box (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 0 : A.psIdl) * Q) w) (cardIffValEq o) P E)
      (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 1 : A.psIdl) * Q) w) (cardIffValEq o) P E)) =
      S.mvPEqEval (botTop top bot ((N 0 : A.psIdl) * Q) s w)
        (cardIffValEq o + cardIffValEq (o ∘ extendTop top bot)) P E := by
    rw [← botTopEq_3 point hP valE2 ackGt_2 _ _ s hxy hxs fxy lieSubalgebra, hSubNeSubNeZero_7, hSubNeSubNeZero_8,
      botTopEq_4 point hP valE2 ackGt_2 _ _ fxy]
    exact ((S.cont P hP).matNeZero.add E _ _ _ valE2 fxy).symm
  have hzs : S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValEq o) P E =
      S.mvPEqEval (botTop top bot ((N 0 : A.psIdl) * Q) s w) (cardIffValEq (o ∘ extendTop top bot)) P E := by
    rw [hPointOrder, botTopEq_4 point hP valE2 ackGt_2 _ _ lieSubalgebra]
  have chartAtEq := (point S P _ E hP lieSubalgebra valE2).metric
  have coe : (fun q => ((cardIffValEq o + cardIffValEq (o ∘ extendTop top bot) : σ × Fin n → ℝ≥0) q : ℝ)) =
      fun q => (cardIffValEq o q : ℝ) + (cardIffValEq (o ∘ extendTop top bot) q : ℝ) := by
    funext q
    simp
  have hzV : cPair (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValEq o) P E)
      (APF.RMA.box (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 0 : A.psIdl) * Q) w) (cardIffValEq o) P E)
        (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 1 : A.psIdl) * Q) w) (cardIffValEq o) P E)) =
      2 * RMA.radius (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValEq o) P E) ^ 2 -
        univFilter_9 top o * S.κ := by
    rw [hr, hV, hzs, (chartAtEq _ _).2.2.2, coe, addEq_547, extendTopEqTop_3 order S ackGt_2 ho,
      extendTopEqPow order S ackGt_2 ho]
    ring
  have hVV : cPair (APF.RMA.box (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 0 : A.psIdl) * Q) w) (cardIffValEq o) P E)
        (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 1 : A.psIdl) * Q) w) (cardIffValEq o) P E))
      (APF.RMA.box (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 0 : A.psIdl) * Q) w) (cardIffValEq o) P E)
        (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 1 : A.psIdl) * Q) w) (cardIffValEq o) P E)) +
      4 * RMA.radius (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValEq o) P E) ^ 2 -
      4 * cPair (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValEq o) P E)
        (APF.RMA.box (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 0 : A.psIdl) * Q) w) (cardIffValEq o) P E)
          (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 1 : A.psIdl) * Q) w) (cardIffValEq o) P E)) =
      2 * (univFilter_9 top o * S.κ) := by
    rw [hzV, hr, hV, (chartAtEq _ _).2.2.2, coe, addEq_547, addEq_589, addEq_589,
      extendTopEqTop_3 order S ackGt_2 ho, extendTopEqPow order S ackGt_2 ho, extendTopEqTop_2 order S ackGt_2 ho,
      powEq_398 order S ho]
    ring
  have hdist : dist (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1))
        (fun v => c v • S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValEq o) P E)
        (onePointSubfield_2 t))
      (APF.RMA.box (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 0 : A.psIdl) * Q) w) (cardIffValEq o) P E)
        (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 1 : A.psIdl) * Q) w) (cardIffValEq o) P E)) ≤
      ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) *
        RMA.radius (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValEq o) P E) := by
    rw [hr, NNReal.coe_sum]
    exact hspecHineq
  rw [hsum]
  exact distLeMul_47 hPolyMembership hdist hzV hVV

end Pair

theorem pointOrder : TypCondCond_8 := by
  intro point order A n S P 𝒜 σ B _ _ _ _ _ w E top bot o hP frame valE2 ackGt_2 ho
  refine ⟨fun s hs => ?_, fun k Q N u s t hQ htsAux hN hu => ?_,
    fun k Q N c s t hQ htsAux hN hu c0 c1 cardLeM => ?_⟩
  · exact matrixEqTop_5 point order hP valE2 ackGt_2 ho frame s 0
      (by rw [zero_sub, map_neg]; exact hs.neg)
  · exact distLeMatrix_13 point order hP valE2 ackGt_2 ho frame k Q N u s t hQ htsAux hN hu
  · exact distLeTop point order hP valE2 ackGt_2 ho frame k Q N c s t hQ htsAux hN hu c0 c1 cardLeM

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end
