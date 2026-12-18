import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbcConstants3
import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps
import Conjectures.Goldbach.AlreadFieldsGeneral.ArtinHasseExponentials2
import Conjectures.Goldbach.AlreadFieldsGeneral.CharPElimination3
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives7
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectBasics2
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations2
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations2Part2
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations3
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations4
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations5
import Conjectures.Goldbach.AlreadFieldsGeneral.RelativeForm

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

/- P.M26161 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits NumberField modularCard
open Arithmetic.E (sm16 LocMes)
variable {A : SmMask} {n : ℕ}
/-- 化简后证明S.SmBd。 -/
private theorem monoAux_23 (parAux_21 : NumberFieldCond_3) (lamAux_85 : SubmDecCond) (S : SubRead A n) {𝒜 σ : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {Z : 𝒜 → sm16} {w : σ → 𝒜 → A.psIdl}
    {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e p m e' p' m' : ℝ} (h : S.SmBd Z w a y e p m)
    (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') : S.SmBd Z w a y e' p' m' := by
  classical
  exact (parAux_21 S).mono h hm fun P hP hR =>
    (lamAux_85 S P Z w a y e p hP hR).opTgt y e' p' (by simpa using he) hp
/-- 由h.1推出A.FamInter。 -/
private theorem arithAllDegreesForm_63 {R : ℕ} {D D' : ℝ} {y : A.M.F} (h : A.FamInter R D y) (hD : D ≤ D') :
    A.FamInter R D' y :=
  ⟨h.1, h.2.1, h.2.2.trans hD⟩
/-- 清分母后证明幂的上界。 -/
private theorem powBoundAux_555 {q u l c : ℝ} (hq : 1 ≤ q) (hu : q ^ 100 ≤ u) (hl : 0 ≤ l)
    (hc : c ≤ u) : c * (l / u ^ 5) ≤ l / q ^ 90 := by
  have hu1 : 1 ≤ u := (one_le_pow₀ hq).trans hu
  have hu0 : 0 < u := one_pos.trans_le hu1
  have hLogBound_46 : q ^ 90 ≤ u ^ 4 :=
    ((pow_le_pow_right₀ hq (by norm_num)).trans hu).trans (le_self_pow₀ hu1 (by norm_num))
  calc c * (l / u ^ 5) ≤ u * (l / u ^ 5) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = l / u ^ 4 := by field_simp
    _ ≤ l / q ^ 90 := div_le_div_of_nonneg_left hl (by positivity) hLogBound_46
/-- 由线性关系推出幂的上界。 -/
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
/-- 用反证法证明幂的上界。 -/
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
/-- 由多项式不等式推出幂的上界。 -/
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
/-- 清分母后证明幂的上界。 -/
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
/-- 由线性关系推出幂的上界。 -/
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
/-- 逐点验证和式恒等式。 -/
private theorem singleSingleApply (j : Fin n) :
    (cardIffValuationEq (n := n) (fun _ : Unit => (j : ℕ) + 1) : Unit × Fin n → ℝ≥0) =
      Pi.single ((), j) 1 := by
  funext q
  obtain ⟨⟨⟩, i⟩ := q
  simp [cardIffValuationEq, Pi.single_apply, Fin.ext_iff]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
/-- 逐点验证该结论。 -/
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
  have hdSCore : 0 ≤ logAux_4 A.F := hP.par.size.2.1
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
  · have hoff : (fun I : Finset (Fin Ω.r) => z + cardAux_18 (insertRangeSubm S Q V U j₀ J t Ω).x I) =
        fun _ => z := by
      funext I
      simp [cardAux_18, insertRangeSubm]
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
        have h1 := mul_le_mul_of_nonneg_right hPowEqLeTrans_12 hdSCore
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
      refine ⟨y, arithAllDegreesForm_63 hy1 ?_, ?_⟩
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
        (fun _ : Unit => (insertRangeSubm S Q V U j₀ J t Ω).row true) (fun _ _ _ => rfl) rfl (fun _ v => by
          simp only [natDeg, RealDep.row]
          change (∑ x : Finset (Fin Ω.r), (if x = ∅ then (1 : A.psIdl) else 0) * (v x : A.psIdl)) = _
          simp)
      obtain ⟨y, hy1, hy2⟩ := hc W hPar_7
      refine ⟨y, arithAllDegreesForm_63 hy1 ?_, monoAux_23 parAux_21 lamAux_85 S hy2 ?_ le_rfl ?_⟩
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
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M58610 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open Arithmetic.E.UFRep (dep3 eNNRealId)
open Arithmetic.E (sm16 saMvP submAux_21)
open APF APF.Ultralimits
open Arithmetic.G (InrD mat2)
section EqSelfIffTrueSqrtEqZero
variable {A : SmMask} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 由整数约束推出cardEqT的上界。 -/
theorem minIsLt {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) :
    |cardEqT σ n κ x y| ≤ if x.1 = y.1 then (n : ℝ) * κ else 0 := by
  have hm : min (x.2 : ℕ) (y.2 : ℕ) + 1 ≤ n := by have := x.2.isLt; omega
  have hm' : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hm
  unfold cardEqT
  split_ifs
  · rw [abs_of_nonneg (mul_nonneg (by positivity) hκ)]
    exact mul_le_mul_of_nonneg_right (by simpa using hm') hκ
  · simp
/-- 改写后证明和式恒等式。 -/
theorem sumEq_152 (f : σ × Fin n → σ × Fin n → ℝ) :
    ∑ x, ∑ y, (if x.1 = y.1 then f x y else 0) = ∑ α, ∑ j, ∑ k, f (α, j) (α, k) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp
/-- 整理多项式得sections的上界。 -/
theorem sumBound_26 (S : SubRead A n) (v : σ × Fin n → ℝ) :
    sections S v v ≤ n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
  have hκ := S.hValueNonneg_3
  calc sections S v v = ∑ x, ∑ y, v x * cardEqT σ n S.κ x y * v y := rfl
    _ ≤ ∑ x, ∑ y, (if x.1 = y.1 then |v x| * (n * S.κ) * |v y| else 0) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        calc v x * cardEqT σ n S.κ x y * v y ≤ |v x * cardEqT σ n S.κ x y * v y| := le_abs_self _
          _ = |v x| * |cardEqT σ n S.κ x y| * |v y| := by rw [abs_mul, abs_mul]
          _ ≤ |v x| * (if x.1 = y.1 then (n : ℝ) * S.κ else 0) * |v y| :=
              mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (minIsLt hκ x y) (abs_nonneg _))
                (abs_nonneg _)
          _ = _ := by split_ifs <;> simp
    _ = ∑ α, ∑ j, ∑ k, |v (α, j)| * (n * S.κ) * |v (α, k)| := sumEq_152 _
    _ = n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
/-- 逐步推得valLtOne的上界。 -/
theorem cBound_8 (S : SubRead A n) (a b : σ × Fin n → ℝ≥0) (B : σ → ℝ) {c : ℝ}
    (hB : ∀ α, ∑ j, |(a (α, j) : ℝ) - b (α, j)| ≤ B α) (hc : 0 ≤ c)
    (h : n * S.κ * ∑ α, B α ^ 2 ≤ c ^ 2) : valLtOne S a b ≤ c := by
  have hnk : 0 ≤ (n : ℝ) * S.κ := mul_nonneg (Nat.cast_nonneg n) S.hValueNonneg_3
  have hsq : ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ≤ ∑ α, B α ^ 2 :=
    Finset.sum_le_sum fun α _ =>
      pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => abs_nonneg _) (hB α) 2
  unfold valLtOne
  calc √(sections S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x) ≤ √(c ^ 2) :=
        Real.sqrt_le_sqrt ((sumBound_26 S _).trans ((mul_le_mul_of_nonneg_left hsq hnk).trans h))
    _ = c := Real.sqrt_sq hc
end EqSelfIffTrueSqrtEqZero
section Weights
variable {n : ℕ}
/-- 用外延性验证和式的上界。 -/
theorem sumLeC {c : ℝ} (hc : 0 ≤ c) (o : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = o then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Finset.univ.filter fun j : Fin n => (j : ℕ) = o).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (ha.trans hb.symm)
  calc ((Finset.univ.filter fun j : Fin n => (j : ℕ) = o).card : ℝ) * c ≤ 1 * c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hc
    _ = c := one_mul c
/-- 借助单调性证明和式的上界。 -/
theorem sumLeAdd_2 {c : ℝ} (hc : 0 ≤ c) (o : ℕ) (f : Fin n → ℝ)
    (hf : ∀ j, f j ≤ (if (j : ℕ) = o then c else 0) + 1) : ∑ j, f j ≤ c + n := by
  calc ∑ j, f j ≤ ∑ j : Fin n, ((if (j : ℕ) = o then c else 0) + 1) :=
        Finset.sum_le_sum fun j _ => hf j
    _ = (∑ j : Fin n, if (j : ℕ) = o then c else 0) + n := by rw [Finset.sum_add_distrib]; simp
    _ ≤ c + n := by gcongr; exact sumLeC hc o
/-- 化简后证明dep3的上界。 -/
theorem depLeAdd_3 (o i : ℕ) (j : Fin n) : (dep3 o i j : ℝ) ≤
    (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold dep3
  split_ifs <;> simp
/-- 由sumLeAdd_2推出和式的上界。 -/
theorem depLeAdd (o i : ℕ) : ∑ j : Fin n, (dep3 o i j : ℝ) ≤ i + n :=
  sumLeAdd_2 (Nat.cast_nonneg i) o _ (depLeAdd_3 o i)
end Weights
section Laws
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
/-- 化简后证明和式恒等式。 -/
theorem matrixEqCard_5 (M : ℝ) :
    ∑ x : mat2 dep, (if x.2 then M else 0) ^ 2 = Fintype.card (InrD dep) * M ^ 2 := by
  simp [Fintype.sum_prod_type, Fintype.sum_bool]
/-- 由多项式不等式推出valLtOne的上界。 -/
theorem depLeLam_3 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) :
    valLtOne K.S (aevalEqCoeff K dep τ) (depAux_5 K dep τ) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam := by
  have hQ := hN.starPos
  have hc : (Fintype.card (InrD dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  refine cBound_8 K.S _ _ (Sum.elim (fun _ => 0) fun x : mat2 dep =>
      if x.2 then 0 else (n : ℝ)) ?_
    (by have := hN.lamStrictBd; positivity) ?_
  · rintro (x | ⟨β, _ | _⟩)
    · simp [aevalEqCoeff, depAux_5]
    · calc ∑ j, |(aevalEqCoeff K dep τ (.inr (β, false), j) : ℝ) - depAux_5 K dep τ (.inr (β, false), j)|
            ≤ ∑ j : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ => by simpa [aevalEqCoeff, depAux_5] using depLeAdd_3 (n := n) (G.InrD.matDep β) 0 j
        _ = _ := by simp
    · simp [aevalEqCoeff, depAux_5]
  · have hs : ∑ α : toLexA K dep, (Sum.elim (fun _ : DepMatrixCarrier K dep => (0 : ℝ))
        (fun x : mat2 dep => if x.2 then 0 else (n : ℝ)) α) ^ 2 =
        Fintype.card (InrD dep) * (n : ℝ) ^ 2 := by
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [hs]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.lam ^ 2 := by positivity
    calc n * K.S.κ * (Fintype.card (InrD dep) * (n : ℝ) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * (K.Q : ℝ) ^ 2) :=
          mul_le_mul hN.mulLeLam
            (mul_le_mul hc (pow_le_pow_left₀ (Nat.cast_nonneg n) hN.addBoundPowPosLe 2) (by positivity) hQ.le)
            (by positivity) (by positivity)
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam) ^ 2 := by nlinarith [h4]
/-- 由线性关系推出幂的上界。 -/
theorem powBoundAux_272 (hN : K.LamLowDepData) : (K.Q : ℝ) ^ 13 + K.Q + 1 ≤ 11 / 10 * (K.Q : ℝ) ^ 13 := by
  have h := hN.powLeF (i := 1) (j := 13) (by norm_num)
  rw [pow_one] at h
  linarith [hN.leTransOnePosLe_2]
/-- 由多项式不等式推出乘积的上界。 -/
theorem depLeLam_2 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) :
    K.L * valLtOne K.S (aevalEqCoeff K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 := by
  have hQ := hN.starPos
  have hc : (Fintype.card (InrD dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  have hM := powBoundAux_272 K hN
  have hq1Aux : (K.Q : ℝ) ^ 13 + 1 ≤ 2 * (K.Q : ℝ) ^ 13 := by linarith [hN.oneLeLam 13]
  have hgd : valLtOne K.S (aevalEqCoeff K dep τ) 0 ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine cBound_8 K.S _ _
      (Sum.elim (fun _ => (K.Q : ℝ) ^ 13 + K.Q + 1) fun _ => 0) ?_
          (by have := hN.lamStrictBd; positivity) ?_
    · rintro (⟨β, i⟩ | x)
      · have hi : ((i : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
          have := Nat.lt_succ_iff.mp i.isLt
          exact_mod_cast this
        calc ∑ j, |(aevalEqCoeff K dep τ (.inl (β, i), j) : ℝ) - (0 : toLexA K dep × Fin n → ℝ≥0)
              (.inl (β, i), j)|
              ≤ ∑ j : Fin n, (dep3 (G.InrD.matDep β) ((i : ℕ) + 1) j : ℝ) :=
                  Finset.sum_le_sum fun j _ => by
                rw [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
                simp only [aevalEqCoeff, rangeInclusionDep]
                split_ifs
                · exact le_rfl
                · simp
          _ ≤ (((i : ℕ) + 1 : ℕ) : ℝ) + n := depLeAdd _ _
          _ ≤ _ := by simp only [Sum.elim_inl]; push_cast; linarith [hN.addBoundPowPosLe]
      · simp [aevalEqCoeff]
    · have hs : ∑ α : toLexA K dep, (Sum.elim (fun _ : DepMatrixCarrier K dep => (K.Q : ℝ) ^ 13 + K.Q + 1)
          (fun _ : mat2 dep => (0 : ℝ)) α) ^ 2 =
          Fintype.card (InrD dep) * ((K.Q : ℝ) ^ 13 + 1) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 := by
        simp [Fintype.sum_sum_type, Fintype.card_prod] <;> ring
      rw [hs]
      have h0 : 0 ≤ (K.Q : ℝ) ^ 13 + K.Q + 1 := by positivity
      have idealAux_67 : 0 ≤ (K.Q : ℝ) ^ 41 * K.lam ^ 2 := by positivity
      calc n * K.S.κ * (Fintype.card (InrD dep) * ((K.Q : ℝ) ^ 13 + 1) *
            ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
          ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * (2 * (K.Q : ℝ) ^ 13) *
              ((11 / 10) ^ 2 * ((K.Q : ℝ) ^ 13) ^ 2)) := by
            refine mul_le_mul hN.mulLeLam
                (mul_le_mul (mul_le_mul hc hq1Aux (by positivity) hQ.le) ?_
              (by positivity) (by positivity)) (by positivity) (by positivity)
            calc ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 ≤ (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2 :=
                  pow_le_pow_left₀ h0 hM 2
              _ = _ := by ring
        _ ≤ ((K.Q : ℝ) ^ 21 * K.lam / 2) ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 hN.leTransOnePosLe) idealAux_67]
  calc K.L * valLtOne K.S (aevalEqCoeff K dep τ) 0 ≤ K.L * ((K.Q : ℝ) ^ 21 * K.lam / 2) :=
        mul_le_mul_of_nonneg_left hgd hN.valuePos_8.le
    _ = (K.Q : ℝ) ^ 13 * K.L * ((K.Q : ℝ) ^ 8 * K.lam / 2) := by ring
    _ = _ := by rw [hN.powEq_14]; ring
/-- 由多项式不等式推出valLtOne的上界。 -/
theorem depLeLam_4 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) (pderivGt : RangeInclusionDepDepData K dep τ) (ω : ι → ℝ≥0) :
    valLtOne K.S (polyMvP K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 * K.lam := by
  have hQ := hN.starPos
  have hc : (Fintype.card (InrD dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  have hM := powBoundAux_272 K hN
  refine cBound_8 K.S _ _ (fun x : mat2 dep => if x.2 then (K.Q : ℝ) ^ 13 + K.Q + 1 else 0) ?_
    (by have := hN.lamStrictBd; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [polyMvP]
    · have hr : ((rangeInc K τ (G.InrD.submatId β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by
        exact_mod_cast (pderivGt.ringHomMembership_2 (G.InrD.submatId β)).2.1
      calc ∑ j, |(polyMvP K dep τ ω ((β, true), j) : ℝ) - (0 : mat2 dep × Fin n → ℝ≥0) ((β, true), j)|
            ≤ ∑ j : Fin n, (dep3 (G.InrD.matDep β) (rangeInc K τ (G.InrD.submatId β)) j : ℝ) :=
                Finset.sum_le_sum fun j _ => by
              rw [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
              simp only [polyMvP]
              split_ifs
              · exact le_rfl
              · simp
        _ ≤ ((rangeInc K τ (G.InrD.submatId β) : ℕ) : ℝ) + n := depLeAdd _ _
        _ ≤ _ := by simp only [if_true]; linarith [hN.addBoundPowPosLe]
  · rw [matrixEqCard_5]
    have h0 : 0 ≤ (K.Q : ℝ) ^ 13 + K.Q + 1 := by positivity
    have pointsAux_14 : 0 ≤ (K.Q : ℝ) ^ 28 * K.lam ^ 2 := by positivity
    calc n * K.S.κ * (Fintype.card (InrD dep) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * ((11 / 10) ^ 2 * ((K.Q : ℝ) ^ 13) ^ 2)) := by
          refine mul_le_mul hN.mulLeLam (mul_le_mul hc ?_ (by positivity) hQ.le) (by positivity)
            (by positivity)
          calc ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 ≤ (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2 :=
                pow_le_pow_left₀ h0 hM 2
            _ = _ := by ring
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 14 * K.lam) ^ 2 := by nlinarith [pointsAux_14]
/-- 分情形证明幂的上界。 -/
theorem depLeLam_5 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) (pderivGt : RangeInclusionDepDepData K dep τ) (ω : ι → ℝ≥0)
    (hω : ∀ l, ω l = τ l ∨ ω l = 0) :
    valLtOne K.S (polyMvP K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0 fun β => ω (G.InrD.submatId β)) ≤
      7 / 10 * (K.Q : ℝ) ^ 2 * K.lam := by
  have hQ := hN.starPos
  have hc : (Fintype.card (InrD dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  refine cBound_8 K.S _ _ (fun x : mat2 dep => if x.2 then 2 + (n : ℝ) else 0) ?_
    (by have := hN.lamStrictBd; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [polyMvP, G.wt]
    · refine sumLeAdd_2 (by norm_num) (G.InrD.matDep β) _ fun j => ?_
      simp only [polyMvP, G.wt, Pi.smul_apply, smul_eq_mul, if_true]
      by_cases hτ : ω (G.InrD.submatId β) = τ (G.InrD.submatId β)
      · obtain ⟨-, -, h1, h2⟩ := pderivGt.ringHomMembership_2 (G.InrD.submatId β)
        by_cases hj : (j : ℕ) = G.InrD.matDep β
        · simp only [hτ, hj, dep3, if_true]
          push_cast
          rw [abs_le]
          constructor <;> linarith
        · simp only [hτ, hj, dep3, if_true, if_false, mul_zero]
          split_ifs <;> simp
      · have h0 : ω (G.InrD.submatId β) = 0 := (hω _).resolve_left hτ
        rw [if_neg hτ, h0]
        split_ifs <;> norm_num
  · rw [matrixEqCard_5]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.lam ^ 2 := by positivity
    have hn2 : 2 + (n : ℝ) ≤ 11 / 10 * K.Q := by linarith [hN.addBoundPowPosLe, hN.leTransOnePosLe]
    calc n * K.S.κ * (Fintype.card (InrD dep) * (2 + (n : ℝ)) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * ((11 / 10) ^ 2 * (K.Q : ℝ) ^ 2)) := by
          refine mul_le_mul hN.mulLeLam (mul_le_mul hc ?_ (by positivity) hQ.le) (by positivity)
            (by positivity)
          calc (2 + (n : ℝ)) ^ 2 ≤ (11 / 10 * (K.Q : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hn2 2
            _ = _ := by ring
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam) ^ 2 := by nlinarith [h4]
/-- 化简后证明G.wt的上界。 -/
theorem depEqMatrixDep {s t : InrD dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) (β : InrD dep) (b : Bool)
    (j : Fin n) : (G.wt dep s t ((β, b), j) : ℝ) ≤ if (j : ℕ) = G.InrD.matDep β then 1 else 0 := by
  unfold G.wt
  dsimp only
  split_ifs <;> simp [(hst β).1, (hst β).2]
/-- 由多项式不等式推出valLtOne的上界。 -/
theorem depLeLam (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) (N : ℕ) (s t : InrD dep → ℝ≥0)
    (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    valLtOne K.S ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam) ∧
      ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := by
  have hQ := hN.starPos
  have hc : (Fintype.card (InrD dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  have hcard : ∑ _x : mat2 dep, (1 : ℝ) = 2 * Fintype.card (InrD dep) := by
    simp [Fintype.card_prod] <;> ring
  constructor
  · refine cBound_8 K.S _ _ (fun _ : mat2 dep => (N : ℝ)) ?_
        (by have := hN.lamStrictBd; positivity) ?_
    · rintro ⟨β, b⟩
      calc ∑ j, |(((N : ℝ≥0) • G.wt dep s t) ((β, b), j) : ℝ) - (0 : mat2 dep × Fin n → ℝ≥0)
            ((β, b), j)|
            ≤ ∑ j : Fin n, if (j : ℕ) = G.InrD.matDep β then (N : ℝ) else 0 :=
                Finset.sum_le_sum fun j _ => by
              rw [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq, Pi.smul_apply,
                  smul_eq_mul,
                NNReal.coe_mul, NNReal.coe_natCast]
              calc (N : ℝ) * (G.wt dep s t ((β, b), j) : ℝ) ≤
                    N * (if (j : ℕ) = G.InrD.matDep β then 1 else 0) :=
                    mul_le_mul_of_nonneg_left (depEqMatrixDep dep hst β b j) (Nat.cast_nonneg N)
                _ = _ := by split_ifs <;> simp
        _ ≤ N := sumLeC (Nat.cast_nonneg N) _
    · have hs : ∑ _x : mat2 dep, (N : ℝ) ^ 2 = 2 * Fintype.card (InrD dep) * (N : ℝ) ^ 2 := by
        rw [← hcard, Finset.sum_mul, one_mul]
      rw [hs]
      have h2 : 0 ≤ (N : ℝ) ^ 2 * (K.Q : ℝ) ^ 2 * K.lam ^ 2 := by positivity
      calc n * K.S.κ * (2 * Fintype.card (InrD dep) * (N : ℝ) ^ 2)
          ≤ (2 / 5 * K.Q * K.lam ^ 2) * (2 * K.Q * (N : ℝ) ^ 2) :=
            mul_le_mul hN.mulLeLam (by gcongr) (by positivity) (by positivity)
        _ ≤ ((N : ℝ) * (9 / 10 * K.Q * K.lam)) ^ 2 := by nlinarith [h2]
  · calc ∑ x, (G.wt (n := n) dep s t x : ℝ) = ∑ α : mat2 dep, ∑ j : Fin n,
          (G.wt dep s t (α, j) : ℝ) :=
          Fintype.sum_prod_type _
      _ ≤ ∑ _α : mat2 dep, (1 : ℝ) := Finset.sum_le_sum fun α _ =>
          (Finset.sum_le_sum fun j _ => depEqMatrixDep dep hst α.1 α.2 j).trans
              (sumLeC zero_le_one _)
      _ = 2 * Fintype.card (InrD dep) := hcard
      _ ≤ 2 * K.Q := by linarith
end Laws
/-- 由hLtAux_13推出该结论。 -/
theorem depPderivGt : DepCondHeightTransferCond_5 := by
  intro _ hLtAux_13 A n ι _ _ K dep τ hN hS
  have pderivGt := hLtAux_13 K dep τ hN hS
  exact ⟨depLeLam_3 K dep τ hN hS, depLeLam_2 K dep τ hN hS, depLeLam_4 K dep τ hN hS pderivGt,
    depLeLam_5 K dep τ hN hS pderivGt, fun N s t hst => depLeLam K dep τ hN hS N s t hst⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M68958 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16)
/-- 逐步推得univFilter_9的上界。 -/
private theorem topLeSum_3 {σ B : Type} [Fintype σ] [Fintype B]
    {top : B → σ} (htop : Function.Injective top) (o : σ → ℕ) :
    univFilter_9 top o ≤ ∑ α, o α := by
  classical
  unfold univFilter_9
  calc (Finset.univ.filter fun β => o (top β) ≠ 0).card
      ≤ ∑ β ∈ Finset.univ.filter (fun β => o (top β) ≠ 0), o (top β) := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun β hβ =>
          Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hβ).2
    _ ≤ ∑ β, o (top β) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ∑ α ∈ Finset.univ.image top, o α :=
        (Finset.sum_image fun _ _ _ _ h => htop h).symm
    _ ≤ ∑ α, o α := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
section Units
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 由1推出L.U的上界。 -/
private theorem arithAllDegreesFormLe (hN : L.FieldEqSubmatrixCond) : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.arithAllDegreesFormLe.1
/-- 由线性关系推出L.S.lam的上界。 -/
private theorem lamBound_3 (hN : L.FieldEqSubmatrixCond) : (1 : ℝ) ≤ L.S.lam :=
  (one_le_pow₀ (by linarith [arithAllDegreesFormLe hN])).trans hN.lam.1
/-- 由线性关系推出L.ρ的上界。 -/
private theorem valuationLeOne_9 (hN : L.FieldEqSubmatrixCond) : (L.ρ : ℝ) ≤ 2 * (L.U : ℝ) ^ 9 * L.S.lam := by
  have hu := arithAllDegreesFormLe hN
  have h₁ : 1 ≤ (L.U : ℝ) ^ 9 * L.S.lam :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (lamBound_3 hN)
  have h₂ : (L.ρ : ℝ) < (L.U : ℝ) ^ 9 * L.S.lam + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith
/-- 由hN.low.1推出幂的上界。 -/
private theorem powBoundAux_1593 (hN : L.FieldEqSubmatrixCond) : (L.U : ℝ) ^ 15 * L.ρ ≤ L.S.ratFuncSubmodule := by
  exact_mod_cast hN.low.1
/-- 由多项式不等式推出乘积至多为一。 -/
private theorem mulLeOne_17 (hN : L.FieldEqSubmatrixCond) : 8 * (L.S.ratFuncSubmodule : ℝ) * L.S.η ≤ 1 := by
  have h := hN.low.2.2.1
  have hη := L.S.hValuePos_2
  have h₀ : 0 ≤ 8 * (L.S.ratFuncSubmodule : ℝ) * L.S.η := by positivity
  have h₁ := Real.sq_sqrt h₀
  unfold SubRead.algIndepEqZero at h
  nlinarith [Real.sqrt_nonneg (8 * (L.S.ratFuncSubmodule : ℝ) * L.S.η)]
/-- 由线性关系推出幂的上界。 -/
private theorem powBd9 (hN : L.FieldEqSubmatrixCond) : (L.U : ℝ) ^ 36 * (1 + L.U) ≤ L.J :=
  le_trans (mul_le_mul_of_nonneg_left (by linarith [hN.size.2.2.1, hN.size.2.2.2])
    (pow_nonneg (by linarith [arithAllDegreesFormLe hN]) 36)) hN.size.1
/-- 由多项式不等式推出L.J至少为一。 -/
private theorem oneBound_6 (hN : L.FieldEqSubmatrixCond) : 1 ≤ L.J := by
  have hu := arithAllDegreesFormLe hN
  have h₁ : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  nlinarith [powBd9 hN]
/-- 由oneBound_6推出L.top非负。 -/
private theorem topNonneg_2 (hN : L.FieldEqSubmatrixCond) : 0 ≤ L.top := by
  have := oneBound_6 hN
  unfold LiftData.top
  positivity
end Units
section Bounds
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 清分母后证明幂的上界。 -/
private theorem powBoundAux_1370 (hN : L.FieldEqSubmatrixCond) {μ : ℝ}
    (hμ : μ ≤ L.U * (2 / 5 * (L.S.lam : ℝ) ^ 2)) :
    √(4 * ((L.U : ℝ) ^ 13 * L.ρ) * L.S.η) + √(2 * (L.U : ℝ) ^ 13 * μ) ≤
      (L.U : ℝ) ^ 13 * (L.ε / 2) := by
  have hu := arithAllDegreesFormLe hN
  have hl := lamBound_3 hN
  have hη := L.S.hValuePos_2
  have hrm := mulLeOne_17 hN
  have hρ := powBoundAux_1593 hN
  have e₁ : √(4 * ((L.U : ℝ) ^ 13 * L.ρ) * L.S.η) ≤ 1 := by
    have h₁ : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule :=
      le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith) (by norm_num : 13 ≤ 15)) (Nat.cast_nonneg _)) hρ
    have h₂ : 4 * ((L.U : ℝ) ^ 13 * L.ρ) * L.S.η ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_right h₁ hη.le]
    exact (Real.sqrt_le_sqrt h₂).trans_eq Real.sqrt_one
  have e₂ : √(2 * (L.U : ℝ) ^ 13 * μ) ≤ (L.U : ℝ) ^ 8 * L.S.lam / 4 := by
    have h₂ : 2 * (L.U : ℝ) ^ 13 * μ ≤ ((L.U : ℝ) ^ 8 * L.S.lam / 4) ^ 2 := by
      calc 2 * (L.U : ℝ) ^ 13 * μ ≤ 2 * (L.U : ℝ) ^ 13 * (L.U * (2 / 5 * (L.S.lam : ℝ) ^ 2)) := by
            gcongr
        _ = 4 / 5 * (L.U : ℝ) ^ 14 * (L.S.lam : ℝ) ^ 2 := by ring
        _ ≤ (L.U : ℝ) ^ 2 / 16 * (L.U : ℝ) ^ 14 * (L.S.lam : ℝ) ^ 2 := by
          have h : (4 / 5 : ℝ) ≤ (L.U : ℝ) ^ 2 / 16 := by nlinarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
            (by positivity)
        _ = ((L.U : ℝ) ^ 8 * L.S.lam / 4) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt h₂).trans_eq (Real.sqrt_sq (by positivity))
  have e₃ : 1 ≤ (L.U : ℝ) ^ 8 * L.S.lam / 4 := by
    have : (100 : ℝ) ≤ (L.U : ℝ) ^ 8 := hu.trans (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have e₄ : (L.U : ℝ) ^ 13 * (L.ε / 2) = (L.U : ℝ) ^ 8 * L.S.lam / 2 := by
    have : (L.U : ℝ) ≠ 0 := by positivity
    unfold LiftData.ε
    field_simp
  rw [e₄]
  linarith
/-- 清分母后证明幂的上界。 -/
private theorem logBd9 (hN : L.FieldEqSubmatrixCond) :
    logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ (L.U : ℝ) ^ 13 * L.h / 3 := by
  have hu := arithAllDegreesFormLe hN
  have hl := lamBound_3 hN
  have hρ := powBoundAux_1593 hN
  have hc := L.S.bGt.nonneg
  have hmgCore := hN.powLeAdd
  unfold logAux_6 LiftData.h
  push_cast
  set u : ℝ := (L.U : ℝ) with starProjectionAux
  set ρ : ℝ := (L.ρ : ℝ) with faAux_2
  set lam : ℝ := (L.S.lam : ℝ) with lamAux_115
  set R : ℝ := (L.S.ratFuncSubmodule : ℝ) with maxAux_118
  have minimalPeriodA : 0 < u := by linarith
  have diffExp : Real.log (2 * u ^ 13 * (u ^ 13 * ρ)) ≤ 2 * u ^ 13 * (u ^ 13 * ρ) :=
    Real.log_le_self (by positivity)
  have h₁ : L.S.c₀ * (u ^ 13 * ρ) ^ 2 * Real.log (2 * u ^ 13 * (u ^ 13 * ρ)) ≤
      2 * (L.S.c₀ * u ^ 52 * ρ ^ 3) := by
    calc _ ≤ L.S.c₀ * (u ^ 13 * ρ) ^ 2 * (2 * u ^ 13 * (u ^ 13 * ρ)) := by gcongr
      _ = _ := by ring
  have h₂ : u ^ 45 * ρ ^ 3 ≤ R ^ 3 := by
    calc u ^ 45 * ρ ^ 3 = (u ^ 15 * ρ) ^ 3 := by ring
      _ ≤ R ^ 3 := pow_le_pow_left₀ (by positivity) hρ 3
  have h₃ : L.S.c₀ * u ^ 105 * ρ ^ 3 ≤ L.J := by
    calc L.S.c₀ * u ^ 105 * ρ ^ 3 = u ^ 60 * (L.S.c₀ * (u ^ 45 * ρ ^ 3)) := by ring
      _ ≤ u ^ 60 * (L.S.c₀ * R ^ 3) := by gcongr
      _ ≤ L.J := hmgCore
  have h₄ : 2 * (L.S.c₀ * u ^ 52 * ρ ^ 3) ≤ L.S.c₀ * u ^ 105 * ρ ^ 3 := by
    have : (2 : ℝ) ≤ u ^ 53 :=
      le_trans (by norm_num) (hu.trans (le_self_pow₀ (by linarith) (by norm_num)))
    calc 2 * (L.S.c₀ * u ^ 52 * ρ ^ 3) ≤ u ^ 53 * (L.S.c₀ * u ^ 52 * ρ ^ 3) := by gcongr
      _ = _ := by ring
  have hJ₁ := oneBound_6 hN
  have h₅ : L.J ≤ u ^ 13 * (lam ^ 2 * L.J / u ^ 3) / 3 := by
    have e : u ^ 13 * (lam ^ 2 * L.J / u ^ 3) / 3 = u ^ 10 * lam ^ 2 / 3 * L.J := by
      field_simp
    have : 1 ≤ u ^ 10 * lam ^ 2 / 3 := by
      have h₆ : (100 : ℝ) ≤ u ^ 10 := hu.trans (le_self_pow₀ (by linarith) (by norm_num))
      have h₇ : 1 ≤ lam ^ 2 := one_le_pow₀ hl
      nlinarith
    rw [e]
    nlinarith
  linarith
/-- 清分母后证明幂的上界。 -/
private theorem topBound_6 (hN : L.FieldEqSubmatrixCond) :
    (L.U : ℝ) ^ 13 * L.top + logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤
      (L.U : ℝ) ^ 14 * L.top := by
  have hu := arithAllDegreesFormLe hN
  have hl := lamBound_3 hN
  have hJA := oneBound_6 hN
  have hm := logBd9 hN
  unfold LiftData.h at hm
  unfold LiftData.top
  set u : ℝ := (L.U : ℝ) with starProjectionAux
  set lam : ℝ := (L.S.lam : ℝ) with lamAux_115
  have minimalPeriodA : 0 < u := by linarith
  have e : u ^ 13 * (lam ^ 2 * L.J / u ^ 3) / 3 = u ^ 10 * (lam ^ 2 * L.J) / 3 := by
    field_simp
  rw [e] at hm
  have hp : 0 ≤ lam ^ 2 * L.J := by positivity
  have h₁ : u ^ 10 * (lam ^ 2 * L.J) / 3 ≤ u ^ 14 * (lam ^ 2 * L.J) := by
    have h₃ : u ^ 10 ≤ u ^ 14 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h₄ := mul_le_mul_of_nonneg_right h₃ hp
    have h₅ : 0 ≤ u ^ 10 * (lam ^ 2 * L.J) := by positivity
    linarith
  have h₂ : u ^ 13 * (u * lam ^ 2 * L.J) + u ^ 14 * (lam ^ 2 * L.J) ≤
      u ^ 14 * (u * lam ^ 2 * L.J) := by
    have e₁ : u ^ 13 * (u * lam ^ 2 * L.J) = u ^ 14 * (lam ^ 2 * L.J) := by ring
    have e₂ : u ^ 14 * (u * lam ^ 2 * L.J) = u * (u ^ 14 * (lam ^ 2 * L.J)) := by ring
    rw [e₁, e₂]
    nlinarith [mul_nonneg (pow_nonneg minimalPeriodA.le 14) hp]
  linarith
/-- 由多项式不等式推出幂的上界。 -/
private theorem topBd4 (hN : L.FieldEqSubmatrixCond) {s : A.psIdl} (hs : localHeight s ≤ 2 * L.J) :
    (L.U : ℝ) ^ 13 * L.top + 4 * ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * localHeight s +
        2 * ((L.U : ℝ) ^ 13 * L.ρ) * logFinrank_2 A.F +
        logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ (L.U : ℝ) ^ 45 * L.top := by
  have hu := arithAllDegreesFormLe hN
  have hl := lamBound_3 hN
  have hJA := oneBound_6 hN
  have hρ := valuationLeOne_9 hN
  have hfl := hN.size.2.1
  have hm := topBound_6 hN
  unfold LiftData.top at hm ⊢
  set u : ℝ := (L.U : ℝ) with starProjectionAux
  set ρ : ℝ := (L.ρ : ℝ) with faAux_2
  set lam : ℝ := (L.S.lam : ℝ) with lamAux_115
  have minimalPeriodA : 0 < u := by linarith
  have hOneBound_25 : 0 ≤ ρ := Nat.cast_nonneg _
  have hq : 0 ≤ lam ^ 2 * L.J := by positivity
  have h₁ : (u ^ 13 * ρ) ^ 2 ≤ 4 * u ^ 44 * lam ^ 2 := by
    calc (u ^ 13 * ρ) ^ 2 ≤ (u ^ 13 * (2 * u ^ 9 * lam)) ^ 2 := by gcongr
      _ = 4 * u ^ 44 * lam ^ 2 := by ring
  have h₂ : 4 * (u ^ 13 * ρ) ^ 2 * localHeight s ≤ 32 * u ^ 44 * (lam ^ 2 * L.J) := by
    calc 4 * (u ^ 13 * ρ) ^ 2 * localHeight s ≤ 4 * (u ^ 13 * ρ) ^ 2 * (2 * L.J) := by gcongr
      _ ≤ 4 * (4 * u ^ 44 * lam ^ 2) * (2 * L.J) := by gcongr
      _ = 32 * u ^ 44 * (lam ^ 2 * L.J) := by ring
  have h₃ : 2 * (u ^ 13 * ρ) * logFinrank_2 A.F ≤ 4 * u ^ 44 * (lam ^ 2 * L.J) := by
    have h₄ : u ^ 22 ≤ u ^ 44 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h₅ : lam ≤ lam ^ 2 := by nlinarith
    calc 2 * (u ^ 13 * ρ) * logFinrank_2 A.F ≤ 2 * (u ^ 13 * ρ) * L.J := by gcongr
      _ ≤ 2 * (u ^ 13 * (2 * u ^ 9 * lam)) * L.J := by gcongr
      _ = 4 * u ^ 22 * (lam * L.J) := by ring
      _ ≤ 4 * u ^ 44 * (lam ^ 2 * L.J) := by gcongr
  have h₆ : u ^ 14 * (u * lam ^ 2 * L.J) ≤ u ^ 44 * (lam ^ 2 * L.J) := by
    have : u ^ 15 ≤ u ^ 44 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc u ^ 14 * (u * lam ^ 2 * L.J) = u ^ 15 * (lam ^ 2 * L.J) := by ring
      _ ≤ u ^ 44 * (lam ^ 2 * L.J) := by gcongr
  have h₇ : 37 * (u ^ 44 * (lam ^ 2 * L.J)) ≤ u ^ 45 * (u * lam ^ 2 * L.J) := by
    have : (37 : ℝ) ≤ u ^ 2 := by nlinarith
    calc 37 * (u ^ 44 * (lam ^ 2 * L.J)) ≤ u ^ 2 * (u ^ 44 * (lam ^ 2 * L.J)) := by gcongr
      _ = u ^ 45 * (u * lam ^ 2 * L.J) := by ring
  have h₈ : 0 ≤ u ^ 13 * (u * lam ^ 2 * L.J) := by positivity
  linarith
/-- 由多项式不等式推出幂的上界。 -/
private theorem zModBd2 (hN : L.FieldEqSubmatrixCond) {s : A.psIdl} (hs : localHeight s ≤ 2 * L.J) :
    localHeight s + (L.U : ℝ) ^ 13 + 1 ≤ 3 * L.J := by
  have hu := arithAllDegreesFormLe hN
  have hJA := powBd9 hN
  have h₁ : (L.U : ℝ) ^ 13 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₂ : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have h₃ : 0 ≤ (L.U : ℝ) ^ 36 * L.U := by positivity
  nlinarith
/-- 由多项式不等式推出幂的上界。 -/
private theorem topBound_17 (hN : L.FieldEqSubmatrixCond) :
    4 * ((L.U : ℝ) ^ 13 * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η +
      2 * (L.U : ℝ) ^ 13 * (3 * L.J) ≤ L.μ₁ / 2 := by
  have hu := arithAllDegreesFormLe hN
  have hρ := powBoundAux_1593 hN
  have hJA := oneBound_6 hN
  have hη := L.S.hValuePos_2
  have htop := topNonneg_2 hN
  obtain ⟨-, hμ, hμ', -⟩ := hN.lamBinEntropy_2
  set u : ℝ := (L.U : ℝ) with starProjectionAux
  set ρ : ℝ := (L.ρ : ℝ) with faAux_2
  have minimalPeriodA : 0 < u := by linarith
  have h₁ : 4 * (u ^ 13 * ρ) * (u ^ 14 * L.top) / L.S.η ≤ L.μ₁ / 4 := by
    have h₂ : 4 * (u ^ 27 * ρ) ≤ 10 * (u ^ 14 * L.S.ratFuncSubmodule) := by
      have h₃ : u ^ 27 * ρ ≤ u ^ 12 * L.S.ratFuncSubmodule := by
        calc u ^ 27 * ρ = u ^ 12 * (u ^ 15 * ρ) := by ring
          _ ≤ u ^ 12 * L.S.ratFuncSubmodule := by gcongr
      have h₄ : u ^ 12 * (L.S.ratFuncSubmodule : ℝ) ≤ u ^ 14 * L.S.ratFuncSubmodule := by
        gcongr
        · linarith
        · norm_num
      have h₅ : 0 ≤ u ^ 14 * (L.S.ratFuncSubmodule : ℝ) := by positivity
      linarith
    calc 4 * (u ^ 13 * ρ) * (u ^ 14 * L.top) / L.S.η = 4 * (u ^ 27 * ρ) * (L.top / L.S.η) := by
          ring
      _ ≤ 10 * (u ^ 14 * L.S.ratFuncSubmodule) * (L.top / L.S.η) := by gcongr
      _ = 40 * L.S.ratFuncSubmodule * (u ^ 14 * L.top) / L.S.η / 4 := by ring
      _ ≤ L.μ₁ / 4 := by gcongr
  have h₅ : 2 * u ^ 13 * (3 * L.J) ≤ L.μ₁ / 4 := by
    have h₆ : (24 : ℝ) ≤ u ^ 2 := by nlinarith
    have h₇ : 0 ≤ u ^ 13 * L.J := by positivity
    calc 2 * u ^ 13 * (3 * L.J) = 6 * (u ^ 13 * L.J) := by ring
      _ ≤ u ^ 2 / 4 * (u ^ 13 * L.J) := by gcongr; linarith
      _ = u ^ 15 * L.J / 4 := by ring
      _ ≤ u ^ 15 * L.J ^ 2 / 4 := by gcongr; nlinarith
      _ ≤ L.μ₁ / 4 := by gcongr
  linarith
end Bounds
/-- 用外延性验证TypCondCond_10。 -/
theorem topBot_11 : TypCondCond_10 := by
  intro finishAux finishAux_11 codeEquivFin A n L hN 𝒜 σ _ _ _ _ B _ Z w o top bot y g c m hle hsum hplAux hy
    parAux_21
  have hM := finishAux L.S
  have hU₀ : 0 < L.U := by have := hN.arithAllDegreesFormLe.1; omega
  obtain ⟨-, -, -, -, hLogEqPosLogEqZeroIff⟩ := codeEquivFin L.S o hle
  obtain ⟨hint, hENNRealGt⟩ := hLogEqPosLogEqZeroIff top bot hplAux
  have elimNode : ∀ v : Fin (L.U ^ 13), |(-(((v : ℕ) : ℤ) + 1))| ≤ ((L.U ^ 13 : ℕ) : ℤ) :=
    fun v => by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.succ_le_of_lt v.2
  have hex : Nonempty (A.SaturatedFil (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1))
      fun v => g v • y) :=
    L.S.bGt.evalEqMap.cardAux_4 (L.U ^ 13) L.ρ (L.U ^ 13) _ _ (fun v v' h => Fin.ext (by simpa using h))
      elimNode (Nat.one_le_pow _ _ hU₀) fun v => ⟨hy.1.valStrictBd (g v), TransIsLtOne.mapTopBot hy.2.1 (g v)⟩
  obtain ⟨C⟩ := hex
  refine ⟨C, fun s hs hsN => ?_⟩
  have hSNeAdd : ∀ v : Fin (L.U ^ 13), s ≠ ((-(((v : ℕ) : ℤ) + 1) : ℤ) : A.psIdl) := fun v => hsN v v.2
  have hSLeMul_2 : ∑ v : Fin (L.U ^ 13), A.D (g v • y) ≤ (L.U : ℝ) ^ 13 * L.top := by
    have hDv : ∀ v, A.D (g v • y) = A.D y := fun v => A.actAbsEq (g v) hy.1
    rw [Finset.sum_congr rfl fun v _ => hDv v, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left hy.2.2 (by positivity)
  have hX : ∑ v : Fin (L.U ^ 13), A.D (g v • y) + logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤
      (L.U : ℝ) ^ 14 * L.top := by
    have := topBound_6 hN
    linarith
  have hT : localHeight s + ((L.U ^ 13 : ℕ) : ℝ) + 1 ≤ 3 * L.J := by
    push_cast
    exact zModBd2 hN hs
  have hμ : (univFilter_9 top o : ℝ) * L.S.κ ≤ L.U * (2 / 5 * (L.S.lam : ℝ) ^ 2) := by
    have h₁ : (univFilter_9 top o : ℝ) ≤ L.U := by
      exact_mod_cast (topLeSum_3 (hplAux.1.comp Sum.inl_injective) o).trans hsum
    exact mul_le_mul h₁ hN.lam.2.2 L.S.hValueNonneg_3 (Nat.cast_nonneg _)
  have hSLeUniv := finishAux_11 L.S Z w (cardIffValuationEq o) top bot C s (c * L.ε) (95 * L.π) m
    ((L.U : ℝ) ^ 14 * L.top) (3 * L.J) (univFilter_9 top o * L.S.κ) hplAux.1 hint hENNRealGt.le hSNeAdd
    hN.low.2.2.2 hX hT parAux_21
  have hH := L.S.bGt.evalEqMap.height C s hSNeAdd
  refine ⟨⟨hH.1, hH.2.1, hH.2.2.trans ?_⟩, ?_⟩
  · have := topBd4 hN hs
    push_cast at this ⊢
    linarith
  · have hErrBd : ((L.U ^ 13 : ℕ) : ℝ) * (c * L.ε) + √(4 * (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) * L.S.η) +
        √(2 * ((L.U ^ 13 : ℕ) : ℝ) * (univFilter_9 top o * L.S.κ)) ≤
        (L.U : ℝ) ^ 13 * (c * L.ε + L.ε / 2) := by
      have := powBoundAux_1370 hN hμ
      push_cast
      linarith
    have hwt : m + (4 * (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η +
        2 * ((L.U ^ 13 : ℕ) : ℝ) * (3 * L.J)) ≤ m + L.μ₁ / 2 := by
      have := topBound_17 hN
      push_cast
      linarith
    exact hM.mono hSLeUniv hwt fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans hErrBd⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M18964 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (ZModCond)
open Arithmetic.G (mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2 oneBd17)
namespace DepSubCond
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : DepPrimesMatrixDepData K dep τ}
/-- 由ops推出a.submAux_47。 -/
theorem succPowLePowRightLe (ops : DepSubCond_2) (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) {T : A.M.Sub Unit}
    {U : matrixDep_5 K dep} {ϱ real38 : ℝ} {c c' : ℕ} (h : a.submAux_47 T U ϱ c) (hLamBd3 : ϱ ≤ real38) (hc : c ≤ c') :
    a.submAux_47 T U real38 c' :=
  (ops a hN hS T T U U ϱ real38 c c' h).1 hLamBd3 hc
/-- 用归纳法证明a.submAux_47。 -/
theorem evalGt_27 (ops : DepSubCond_2) (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → matrixDep_5 K dep) (ϱ : ℝ) (c : ℕ) (x : sm6 α)
    (hx : x.ForAllA fun i => a.submAux_47 (f i) (U i) ϱ c) (hc : saMvP2 x * (c + 1) ≤ K.Q ^ 9) :
    a.submAux_47 (x.eval f) (fun P E => x.eval fun i => U i P E)
      (saMvP2 x * ϱ + ((saMvP2 x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60)) (saMvP2 x * (c + 1) - 1) := by
  induction x with
  | atom i => exact succPowLePowRightLe ops hN hS hx (by simp [saMvP2]) (by simp [saMvP2])
  | sup x y ihx ihy =>
    have hw : saMvP2 (sm6.sup x y) = saMvP2 x + saMvP2 y := rfl
    have hpx : 0 < saMvP2 x * (c + 1) := Nat.mul_pos (oneBd17 x) c.succ_pos
    have hpy : 0 < saMvP2 y * (c + 1) := Nat.mul_pos (oneBd17 y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine succPowLePowRightLe ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).1
      (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega
  | inf x y ihx ihy =>
    have hw : saMvP2 (sm6.inf x y) = saMvP2 x + saMvP2 y := rfl
    have hpx : 0 < saMvP2 x * (c + 1) := Nat.mul_pos (oneBd17 x) c.succ_pos
    have hpy : 0 < saMvP2 y * (c + 1) := Nat.mul_pos (oneBd17 y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine succPowLePowRightLe ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).2
      (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega
/-- 由线性关系推出RLat.rkDist的上界。 -/
theorem powBoundAux_857 (algMapGt : NumberFieldCond_3) (hR : DepCond_3) (box : SubmCardCond_5) (ops : DepSubCond_2)
    (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) {T T' : A.M.Sub Unit} {U : matrixDep_5 K dep} {ϱ real38 : ℝ}
    {c c' : ℕ} (hT : a.submAux_47 T U ϱ c) (hT' : a.submAux_47 T' U real38 c') (hcc : c + c' ≤ K.Q ^ 9) :
    RLat.rkDist T T' ≤ 2 * (ϱ + real38 + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨hsup, hinf⟩ := (ops a hN hS T T' U U ϱ real38 c c' hT).2 hT' hcc
  obtain ⟨-, -, h₁⟩ := hsup
  obtain ⟨-, -, h₂⟩ := hinf
  have hfam : K.S.GradedFam a.F ((90 : ℕ) * K.π) :=
    ((box K hN).2 a.F a.wittVec4 a.hElimGt (hR K dep τ hN hS).card.2.2).1 (fun α => (a.size α).2) 90
      (by norm_num)
  have hμ : 0 ≤ K.μ := (mul_nonneg (by positivity) hN.lamBinEntropy_2.1).trans hN.lamBinEntropy_2.2.1
  have hPowEqBy_176 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have h9Aux : K.Q ^ 9 * 4 ≤ K.Q ^ 60 := by
      calc K.Q ^ 9 * 4 ≤ K.Q ^ 9 * K.Q ^ 51 :=
            Nat.mul_le_mul_left _ (le_trans (by have := hN.hLe_4; omega)
              (Nat.le_self_pow (by norm_num) _))
        _ = K.Q ^ 60 := by rw [← pow_add]
    have h1 : 1 ≤ K.Q ^ 9 := Nat.one_le_pow _ _ (by have := hN.hLe_4; omega)
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, hPW, hP₁, hP₂⟩ := (algMapGt K.S).cardAux_4 ((algMapGt K.S).and h₁ h₂) (by
    have hm := mul_le_mul_of_nonneg_right hPowEqBy_176 hμ
    push_cast at hm ⊢
    linarith [hN.logBd])
  obtain ⟨E, hE⟩ := hfam P hPW
  have hEImpl : ZModCond ((P.1 : ℕ) ^ n) a.F E (90 * K.π) := by exact_mod_cast hE
  have hd₁ := hP₁ E hEImpl
  have hd₂ := hP₂ E hEImpl
  simp only [sup_idem] at hd₁
  simp only [inf_idem] at hd₂
  have v₁ := RLat.subBd (A.polyE P (T ⊔ T')) (U P E)
  have v₂ := RLat.subBd (A.polyE P (T ⊓ T')) (U P E)
  have r₁ : RLat.val (A.polyE P (T ⊔ T')) = RLat.val (T ⊔ T') := A.rank_red P _
  have r₂ : RLat.val (A.polyE P (T ⊓ T')) = RLat.val (T ⊓ T') := A.rank_red P _
  rw [r₁, abs_le] at v₁
  rw [r₂, abs_le] at v₂
  change RLat.val (T ⊔ T') - RLat.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]
end DepSubCond
set_option maxRecDepth 4096 in
/-- 由多项式不等式推出DepCondCond_26。 -/
theorem boxOps : DepCondCond_26 := by
  intro algMapGt hR box ops A n ι _ _ K dep τ a hN hS
  refine ⟨fun f U ϱ c x hx hc => ?_, fun T T' U ϱ real38 c c' hT hT' hcc =>
    DepSubCond.powBoundAux_857 algMapGt hR box ops hN hS hT hT' hcc⟩
  have he : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  refine DepSubCond.succPowLePowRightLe ops hN hS (DepSubCond.evalGt_27 ops hN hS f U ϱ c x hx hc) ?_
    (Nat.sub_le _ _)
  have hw : (1 : ℝ) ≤ saMvP2 x := by exact_mod_cast oneBd17 x
  nlinarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M20773 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (ZModCond)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 验证l.map的上界。 -/
private theorem sumBound_106 {α : Type} (f : α → ℕ) :
    ∀ {l : List α} {x : α}, x ∈ l → f x ≤ (l.map f).sum
  | [], _, h => absurd h (by simp)
  | y :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · rw [List.map_cons, List.sum_cons]
      exact (sumBound_106 f h).trans (Nat.le_add_left _ _)
/-- 验证属于hS.mono。 -/
private theorem sumGt_18 {A : SmMask} {n : ℕ} {S : SubRead A n} (hS : MonoAndAllPData S) {α : Type}
    (sz : α → ℕ) (c : ℝ) (r : α → A.prodMes → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.EvalGtNcard (sz x * c) (r x)) →
      S.EvalGtNcard ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P
  | [], _ => hS.mono (hS.of_forall (q := fun _ => True) fun _ _ => trivial) (by simp)
      fun _ _ _ x hx => absurd hx (by simp)
  | x :: l, h => by
    refine hS.mono (hS.and (h x (List.mem_cons.2 (Or.inl rfl)))
      (sumGt_18 hS sz c r l fun y hy => h y (List.mem_cons.2 (Or.inr hy))))
      (le_of_eq (by simp only [List.map_cons, List.sum_cons, Nat.cast_add]; ring)) ?_
    intro P _ hP y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hP.1, hP.2 y hy]
/-- 由线性关系推出DepLiouville。 -/
theorem varArithHouse : DepLiouville := by
  intro varArith house depCond_8 boxFrame liouvilleAux_8 liouvilleAux_7 A n ι _ _ K dep τ a hK hS V 𝒲 M epAux_3 hsum hM hLogEqBy_33
    M' hM' hLogNonneg_7
  have hL := varArith K.S
  have hμ : 0 ≤ K.μ := hK.valueNonneg_10
  have injectiveWord : ∀ x ∈ 𝒲, K.S.EvalGtNcard (saMvP2 x * (4 * K.μ)) fun P =>
      ∀ E, ZModCond ((P.1 : ℕ) ^ n) a.F E (90 * K.π) →
        RLat.rkDist (A.polyE P (x.eval V.val)) (x.eval fun i => specialisesElim K i.y i.s i.t (i.β * K.sig) P E) ≤
          saMvP2 x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : saMvP2 x ≤ K.Q := (sumBound_106 saMvP2 hx).trans hsum
    have h9Aux : 100 * K.Q ^ 1 ≤ K.Q ^ 9 := hK.powBoundAux_13 (by norm_num)
    have htLeRk : saMvP2 x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at h9Aux; omega
    have hTSubsetIcc := (liouvilleAux_8 a hK hS).1 V.val (fun i => specialisesElim K i.y i.s i.t (i.β * K.sig))
      (5 / (K.Q : ℝ) ^ 4) 3 x
      (sm6.ForAllA.mono (fun i hi => ((liouvilleAux_7 a hK hS V).2 i hi).2) (epAux_3 x hx)) htLeRk
    exact hL.mono hTSubsetIcc.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have hallAux := sumGt_18 hL saMvP2 (4 * K.μ) _ 𝒲 injectiveWord
  have hunit := hL.unit M (K.Q * K.J) hM hLogEqBy_33
  have hPowerSeriesDistinct := hL.unit M' K.J hM' ((house M' M').2.1.trans hLogNonneg_7)
  obtain ⟨P, hPW, ⟨⟨hMemCons, hPowBound_76⟩, hMemCons_2⟩, realAux_31⟩ :=
    hL.cardAux_4 (hL.and (hL.and (hL.and hallAux hunit) hPowerSeriesDistinct) (hL.ne a.q)) (hK.xLtCard (by
      have h1 : ((𝒲.map saMvP2).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) (by linarith)
      have hJA : (K.Q : ℝ) * K.J ≤ K.μ := by
        have := mul_le_mul_of_nonneg_right (hK.relLe (i := 1) (j := 20) (by norm_num))
          hK.valuePos_3.le
        rw [pow_one] at this
        exact this.trans hK.powBoundAux_83
      have hJ' : K.J ≤ (K.Q : ℝ) * K.J := le_mul_of_one_le_left hK.valuePos_3.le hK.leTransOnePosLe_2
      have h3 : 1 ≤ K.μ := hK.oneBound_22
      have h4 : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.powLeF (by norm_num)
      rw [pow_one] at h4
      have h5 : (4 * (K.Q : ℝ) + 5) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
        mul_le_mul_of_nonneg_right (by linarith [hK.leTransOnePosLe]) hμ
      linarith))
  have hcard := (depCond_8 K dep τ hK hS).card.2.2
  obtain ⟨E, hE⟩ :=
    ((boxFrame K hK).2 a.F a.wittVec4 a.hElimGt hcard).1 (fun α => (a.size α).2) 90 (by norm_num) P hPW
  have hEImpl : ZModCond ((P.1 : ℕ) ^ n) a.F E (90 * K.π) := by exact_mod_cast hE
  refine ⟨P, hPW, realAux_31, hPowBound_76, hMemCons_2, E, hEImpl.1, fun x hx => ?_⟩
  have hd := hMemCons x hx E hEImpl
  have hvAux : RLat.val (A.polyE P (x.eval V.val)) = RLat.val (x.eval V.val) := A.rank_red P _
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.powBd2 4) (hK.relLe (by norm_num))
  rw [← hvAux]
  refine (RLat.subBd _ _).trans
    (hd.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  have : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M82505 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
namespace DepForAllDataCond
/-- 逐点验证B.actFil恒等式。 -/
theorem arithEq_10 {F' : Type} [Field F'] (B : GsGeo F') (g : APF.Ultralimits.sgEquiv)
    {S : B.M.Sub Unit} (hS : (B.act.hom g).app Unit S = S) : B.actFil g (L2F.ofLatEl S) = L2F.ofLatEl S := by
  refine L2F.ext (funext fun c => ?_)
  rw [GsGeo.stepEqAct, L2F.stepEqBot2]
  split_ifs
  · simp
  · exact hS
  · simp
/-- 由线性关系推出幂的上界。 -/
theorem powBoundAux_764 {A : SmMask} {n : ℕ} {K : RealDep A n} (hK : K.LamLowDepData) {α : Type} (x : sm6 α)
    (htLeRk : saMvP2 x ≤ K.Q) :
    (saMvP2 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
  have hsz' : (saMvP2 x : ℝ) ≤ K.Q := by exact_mod_cast htLeRk
  have e₁ : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    one_div_le_one_div_of_le (hK.powBd2 32) (hK.relLe (by norm_num))
  have e₂ : (saMvP2 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤
      (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
    calc (saMvP2 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60)
        ≤ (saMvP2 x : ℝ) * (2 / (K.Q : ℝ) ^ 32) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [show (2 : ℝ) / (K.Q : ℝ) ^ 32 = 1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 32 by ring]
          linarith
      _ ≤ (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
          rw [pow_one]
          exact mul_le_mul_of_nonneg_right hsz' (by positivity)
  have e₃ : (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) = 2 / (K.Q : ℝ) ^ 31 := hK.powEq_15 2 rfl
  have e₄ : 100 * (1 / (K.Q : ℝ) ^ 31) ≤ 1 / (K.Q : ℝ) ^ 30 :=
    hK.powBoundAux_20 zero_le_one (by norm_num)
  have e₅ : (1 / (K.Q : ℝ) ^ 15) ^ 2 = 1 / (K.Q : ℝ) ^ 30 := by
    rw [div_pow, one_pow, ← pow_mul]
  have e₆ : (2 : ℝ) / (K.Q : ℝ) ^ 31 = 2 * (1 / (K.Q : ℝ) ^ 31) := by ring
  have hPowEqOneDivPos : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 31 := one_div_pos.2 (hK.powBd2 31)
  rw [e₅]
  linarith
end DepForAllDataCond
open DepForAllDataCond in
/-- 由多项式不等式推出DepCondCond_22。 -/
theorem fixDep : DepCondCond_22 := by
  intro _ fix liouvilleAux_8 liouvilleAux_7 A n ι _ _ K dep τ a hK hS V x hx htLeRk
  have hat : x.ForAllA fun i => a.submAux_47 (V.val i) (V.coordPart i) (1 / (K.Q : ℝ) ^ 32) 3 :=
    sm6.ForAllA.mono (fun i hi => ((liouvilleAux_7 a hK hS V).2 i hi).1) hx
  have hc : saMvP2 x * (3 + 1) ≤ K.Q ^ 9 := by
    have h₁ := hK.powBoundAux_13 (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at h₁
    generalize K.Q ^ 9 = M at h₁ ⊢
    omega
  have hc' : ((saMvP2 x * (3 + 1) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  obtain ⟨injectiveWord, hdegAux, B, hB, hDepGtEq⟩ := (liouvilleAux_8 a hK hS).1 V.val V.coordPart _ _ x hat hc
  have hfix : SubgroupEquivLocCond (K := K) (dep := dep) fun P E => x.eval fun i => V.coordPart i P E :=
    (fix K dep).2 V.coordPart x fun i => (fix K dep).1 _ _ _ _
  have hdim : (0 : ℝ) ≤ A.dim := zero_le_one.trans A.one_le_dim
  refine ⟨injectiveWord, ?_, fun N => ⟨B, hB.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc' hK.valueNonneg_10) hdim), fun P hP logHt8 E hE => ?_⟩⟩
  · have := mul_le_mul_of_nonneg_right hc' hK.valuePos_12.le
    linarith
  have hd := hDepGtEq P hP logHt8
  refine ⟨(N : ℝ≥0) • L2F.ofLatEl (x.eval fun i => V.coordPart i P E), fun h hh => ?_, ?_⟩
  · change (A.rkBd P).actFil h _ = _
    rw [GsGeo.sgAbsEq, arithEq_10 _ h (hfix P hP E hE.1 h hh)]
  · rw [SmMask.resE, APF.RMA.distE, SmMask.resEqRed2, NNReal.coe_natCast, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
    have key : dist (L2F.ofLatEl (A.polyE P (x.eval V.val))) (L2F.ofLatEl (x.eval fun i => V.coordPart i P E)) ^ 2
        ≤ (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
      rw [APF.L2F.InfEqLeftStep.dist19]
      exact (hd E hE).trans (powBoundAux_764 hK x htLeRk)
    have h₀ : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 15 := (one_div_pos.2 (hK.powBd2 15)).le
    have h₁ := dist_nonneg (x := L2F.ofLatEl (A.polyE P (x.eval V.val)))
      (y := L2F.ofLatEl (x.eval fun i => V.coordPart i P E))
    generalize (1 : ℝ) / (K.Q : ℝ) ^ 15 = r at key h₀ ⊢
    generalize dist (L2F.ofLatEl (A.polyE P (x.eval V.val)))
      (L2F.ofLatEl (x.eval fun i => V.coordPart i P E)) = δ at key h₁ ⊢
    nlinarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M91769 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam Matrix
namespace MatrixSubCond
variable {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 用外延性验证乘积恒等式。 -/
theorem fromRowsEqT (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    projLeftMat κ ι * fromRows t (c • (1 : Matrix ι ι ℤ)) = t := by
  ext k i
  simp [Matrix.mul_apply, projLeftMat]
/-- 改写后证明乘积恒等式。 -/
theorem fromColsEq_5 (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * fromRows t (c • (1 : Matrix ι ι ℤ)) =
        c • 1 := by
  rw [fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]
omit [Fintype ι] [Fintype κ] in
/-- 改写后证明fromRows的上界。 -/
theorem fromRowsLeQ [DecidableEq ι] {t : Matrix κ ι ℤ} {q : ℕ}
    (ht : ∀ k i, (t k i).natAbs ≤ q) :
    ∀ k i, (fromRows t ((q : ℤ) • (1 : Matrix ι ι ℤ)) k i).natAbs ≤ q := by
  rintro (k | k) i
  · exact ht k i
  · change ((q : ℤ) * (1 : Matrix ι ι ℤ) k i).natAbs ≤ q
    rw [Matrix.one_apply]
    split_ifs <;> simp
/-- 逐点验证交的上界。 -/
theorem submSystemBound_8 (A : SmMask) [DecidableEq ι] (t : Matrix κ ι ℤ) (c : ℤ) (S : A.M.Sub ι) :
    S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ) ≤
      SMS.Sub.comap (matZ A.F (fromRows t (c • (1 : Matrix ι ι ℤ))) - matZ A.F (c • inclRightMat κ ι))
        (⊥ : A.M.Sub (κ ⊕ ι)) := by
  intro x hx
  have h0 : arAct A.M.W (matZ A.F t) x = 0 := (Submodule.mem_bot A.F).1 (SMS.Sub.sysActIff.1 hx.2)
  refine SMS.Sub.sysActIff.2 ((Submodule.mem_bot A.F).2 ?_)
  rw [arAct8, sub_eq_zero]
  funext j
  rcases j with k | i
  · have := congrFun h0 k
    simp only [arEqSum, Pi.zero_apply, matZ, Matrix.map_apply] at this
    simpa [arEqSum, matZ, inclRightMat] using this
  · simp only [arEqSum, matZ, Matrix.map_apply, fromRows_apply_inr, Matrix.smul_apply,
        smul_eq_mul, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [inclRightMat, Matrix.one_apply]
end MatrixSubCond
open MatrixSubCond in
/-- 由线性关系推出MatrixSubCond。 -/
theorem hqNatCastNeZero (mul : ElimCondValuationCond.MatrixSubCond_7) (ratIm : ElimCondValuationCond.MatrixSubCond_4) (proj : ElimCondValuationCond.SubMatrixCond_2)
    (smul : ElimCondValuationCond.SubMatrixCond) (congr : ElimCondValuationCond.MatrixSubCond_6) : MatrixSubCond := by
  intro A ι κ _ _ _ _ t S q hS hq ht
  change ElimCondValuationCond.addLeCard A S t ≤ _
  have hq' : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  set g : Matrix (κ ⊕ ι) ι ℤ := fromRows t ((q : ℤ) • 1) with hg
  have hkerAux : A.B.toGsGeo.StepGen (S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ)) :=
    SMS.GeneratedBy.inf hS (SMS.GeneratedBy.comap _ (SMS.GeneratedBy.bot κ))
  have hmul := mul A (projLeftMat κ ι) g S hS
  rw [fromRowsEqT, congr A g ((q : ℤ) • inclRightMat κ ι) _ (submSystemBound_8 A t _ S),
      smul A _ _ hkerAux hq',
    Int.cast_natCast, Nat.abs_cast] at hmul
  have himgAux := ratIm A g (fromCols 0 1) (q : ℤ) q S hS hq' (fromColsEq_5 t _)
      (fromRowsLeQ ht)
  have hCutEqMin := proj A (S.map (matZ A.F g)) (SMS.GeneratedBy.map _ hS)
  have hrows := MatCalculus.cardBd11 (g := g) fun _ =>
      ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have h₁ := MatCalculus.logBd147 (m := Fintype.card (κ ⊕ ι)) (x := 1 + Fintype.card ι) (by positivity)
    (by simp [Fintype.card_sum])
  have h₂ := MatCalculus.logBd132 (Fintype.card (κ ⊕ ι))
  rw [FMS.rankMapKer (matZ A.F t) S, add_mul] at himgAux
  rw [add_comm (Fintype.card ι), ← Fintype.card_sum]
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open Arithmetic.AllDegreesForm
namespace LogDegCond_2
/-- 由多项式不等式推出对数非负。 -/
theorem logNonneg_19 (H R : ℕ) (hR : 1 ≤ R) : 0 ≤ Real.log (2 * (H : ℝ) * R) := by
  rcases Nat.eq_zero_or_pos H with h0 | hpos
  · simp [h0]
  · apply Real.log_nonneg
    have hH : (1 : ℝ) ≤ H := by exact_mod_cast hpos
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith
end LogDegCond_2
/-- 由多项式不等式推出LogDegCond_2。 -/
theorem gamSumEmpty (gam : SubBigOperators.PrimesLogCond_2) : LogDegCond_2 := by
  intro A k E e he hR
  have h := gam A E e ∅ hR he
  rw [Finset.sum_empty] at h
  have hL := LogDegCond_2.logNonneg_19 E.H E.sumR hR
  have hsq : 0 ≤ (E.sumR : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hsq hL]
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
end

/- P.M88702 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
namespace MatrixSubCond_3
variable (A : SmMask)
/-- 用外延性验证乘积为一。 -/
theorem mulEqOne_17 {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    reindexMat A.F e * reindexMat A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [reindexMat, Ne.symm hk])
    (by simp)]
  simp [reindexMat, Matrix.one_apply, eq_comm]
/-- 由subEqTop5推出A.M.Sub恒等式。 -/
theorem subEqTop_19 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    (⊤ : A.M.Sub ι).map (reindexMat A.F e) = ⊤ :=
  SMS.Sub.subEqTop5 (mulEqOne_17 A e)
/-- 改写后证明A.dg.deg恒等式。 -/
theorem degEq_9 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← subEqTop_19 A e, A.dg.reindex e ⊤ (SMS.GeneratedBy.top ι)]
/-- 改写后证明A.dg.deg恒等式。 -/
theorem degEq_5 (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← SMS.Sub.subEqTop11, A.dg.directSum _ _ (SMS.GeneratedBy.top ι) (SMS.GeneratedBy.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.degEqZero2
  rw [unit, add_zero]
/-- 用归纳法证明A.dg.deg为零。 -/
theorem degEqZero_7 (n : ℕ) : A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← degEq_5, degEq_9 A (Equiv.emptySum (Fin 0) Unit)]
    exact A.degEqZero2
  | succ n ih =>
    rw [← degEq_9 A ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm),
      degEq_5, ih]
/-- 改写后证明A.dg.deg为零。 -/
theorem degEqZero2 (ι : Type) [Fintype ι] : A.dg.deg (⊤ : A.M.Sub ι) = 0 := by
  classical
  rw [degEq_9 A (Fintype.equivFin ι), degEqZero_7]
/-- 改写后证明Summable。 -/
theorem summGtLog {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : A.M.Sub ι}
    (hS : A.B.toGsGeo.StepGen S) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (A.B.localReal ℓ t S).toReal :=
  (ENNReal.summable_toReal (A.dg.summable t S hS)).congr fun ℓ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
/-- 分情形证明evalNeElim的上界。 -/
theorem natAbsLeN {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {t : Matrix κ ι ℤ} {N : ℕ}
    (hN : 1 ≤ N) (ht : maxAbs t ≤ N) (k : κ) (j : ι ⊕ κ) : (RedEmptyLeft.evalNeElim t k j).natAbs ≤ N := by
  rcases j with i | j
  · exact (Finset.le_sup (f := fun p : κ × ι => (t p.1 p.2).natAbs) (Finset.mem_univ (k, i))).trans ht
  · by_cases h : k = j
    · simpa [RedEmptyLeft.evalNeElim, Matrix.one_apply, h] using hN
    · simp [RedEmptyLeft.evalNeElim, h]
end MatrixSubCond_3
open MatrixSubCond_3 in
/-- 由线性关系推出MatrixSubCond_3。 -/
theorem subDirectSumSubms_2 (volume : MatrixSubCond) (graph : MatrixSubCond_5) : MatrixSubCond_3 := by
  intro A ι κ _ _ _ _ t Λ N s hΛ hN ht
  have hS : A.B.toGsGeo.StepGen ((⊤ : A.M.Sub ι).directSum Λ) := SMS.GeneratedBy.dirSubmodules (SMS.GeneratedBy.top ι) hΛ
  have intE := volume A (RedEmptyLeft.evalNeElim t) _ N hS (by omega) (natAbsLeN hN ht)
  have cut := graph A t Λ hΛ
  have ker : ((⊤ : A.M.Sub ι).directSum Λ) ⊓ SMS.Sub.comap (matZ A.F (RedEmptyLeft.evalNeElim t)) ⊥ =
      RedEmptyLeft.evalNeEqSm (matZ A.F t) Λ := by
    rw [RedEmptyLeft.oneApplyEq]
  have split : A.dg.deg ((⊤ : A.M.Sub ι).directSum Λ) = A.dg.deg Λ := by
    rw [A.dg.directSum _ _ (SMS.GeneratedBy.top ι) hΛ, degEqZero2, zero_add]
  have rank : FMS.rank (((⊤ : A.M.Sub ι).directSum Λ).map (matZ A.F (RedEmptyLeft.evalNeElim t))) ≤ Fintype.card κ :=
    (FMS.powSucc le_top).trans_eq (by rw [FMS.rankmass, A.mass, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N))
  have tau : ∑ ℓ ∈ s, Real.log ℓ * (A.B.localReal ℓ (RedEmptyLeft.evalNeElim t) ((⊤ : A.M.Sub ι).directSum Λ)).toReal ≤
      A.B.globalDefect (RedEmptyLeft.evalNeElim t) ((⊤ : A.M.Sub ι).directSum Λ) :=
    (summGtLog A _ hS).sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have sizes : Fintype.card (ι ⊕ κ) + Fintype.card κ = Fintype.card ι + 2 * Fintype.card κ := by
    rw [Fintype.card_sum]; ring
  have mono : lamBinEnt (Fintype.card ι + Fintype.card κ) ≤ lamBinEnt (Fintype.card ι + 2 * Fintype.card κ) := monotone4 (by omega)
  rw [ker, split, sizes] at intE
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end

/- P.M70586 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
/-- 由dep推出DepStdCond_3。 -/
theorem depFinrankBound (depCond_8 : DepCond_3) (ref : DepStdCond_4) (good : DepStdCond)
    (weierstrassPE : DepPrimesCond_4) (top : DepPrimesCond_3)
    (mvP4 : DepPrimesCond_7) (small : DepPrimesCond_9) (mvPEqLam : DepPrimesCond_6) (mvPDvdEval : DepPrimesCond_8)
    (atTopAlgebraMap : DepPrimesCond_10) :
    DepStdCond_3 := by
  intro A n ι _ _ K dep τ hK sh rkBd7 M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, oneDivisibility, clean⟩ := good K dep τ hK.num sh R rkBd7 M hc hM hM'
  obtain ⟨valuationBound, mv, existsFull, off⟩ := atTopAlgebraMap K dep τ hK.num sh R q m hq
  have r := depCond_8 K dep τ hK.num sh
  refine ⟨⟨q, R.mvPEqEval q m, R.F, logLeRk2 K dep ∘ algMap K dep τ, fun l => m * rangeInc K τ l, mv, hq.le,
    ((A.natNeEval2 q).intgIdL _ 0).2.1, R.depFilter, fun α => ⟨(r.kind.2 α ▸ (r.size (algMap K dep τ α)).1 :),
        (r.size _).2⟩, valuationBound, existsFull, fun z hz => (off z hz).2,
    (weierstrassPE K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq,
        mvP4 K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, oneDivisibility, fun ω hω hτ =>
        ⟨R.sub19 q m ω, ((A.natNeEval2 q).intgIdL _ 0).2.1,
    mvPEqLam K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp =>
      mvPDvdEval K dep τ hK.num sh R q m hq ω z _ supp (off z fun l I => (hz l I).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))).1⟩⟩
/-- 汇集finishAux、transfer等数据。 -/
structure SchemeBranchSmoothCurveIntegralData : Prop where
  finishAux : HeightTransferCond_16
  arithAllDegreesForm_7 : HeightTransferCond_22
  transfer : HeightTransferCond
  finishAux_9 : HeightTransferCond_23
  finishAux_4 : HeightTransferCond_8
  finishAux_3 : HeightTransferCond_11
  finishAux_6 : HeightTransferCond_14
  finishAux_10 : HeightTransferCond_15
  finishAux_12 : HeightTransferCond_26
  finishAux_15 : HeightTransferCond_9
  finishAux_8 : HeightTransferCond_12
  finishAux_11 : HeightTransferCond_13
  finishAux_2 : HeightTransferCond_10
  finishAux_17 : HeightTransferCond_19
  heightTransferHlocMon : HeightTransferCond_27
  finishAux_7 : HeightTransferCond_20
  midpoint : HeightTransferCond_18
  finishAux_5 : HeightTransferCond_17
  finishAux_13 : TypCondCardCondCond_2
  finishAux_14 : HeightTransferDepCondCond_5
  finishAux_16 : ArithAllDegreesFormCond_35
/-- 由定义得OrderReduction。 -/
theorem transferHeightTransfer (arith : ∃ A : AGG, PrimesMatrixCond A) (extend : NumberFieldCond_14)
    (bGt : ModelCondCond_3) (finishAux_18 : NumberFieldPrimesCond)
    (finrankFinrankPos_4 : NumberFieldCond_13) (finishAux_19 : NumberFieldIndicatorEq)
    (level : MaxLogCond_4) (evalEqPow : SchemeBranchSmoothCurveIntegralData)
    (st : BirationalData) : OrderReduction := by
  have finishAux : NumberFieldCond_3 := evalEqPow.finishAux finishAux_18
  have arithAllDegreesForm_7 : NumberFieldExpCond_2 := evalEqPow.arithAllDegreesForm_7
  have transfer : HtTransferA := evalEqPow.transfer finishAux
  have finishAux_9 : ArithAllDegreesFormCond_12 := evalEqPow.finishAux_9
  have finishAux_4 : TypCond_2 := evalEqPow.finishAux_4
  have finishAux_3 : SubmDecCond := evalEqPow.finishAux_3
  have finishAux_6 : SubmFamCond := evalEqPow.finishAux_6
  have finishAux_10 : SubmElimCond := evalEqPow.finishAux_10
  have finishAux_12 : SubmFamCond_2 := evalEqPow.finishAux_12 finishAux transfer finishAux_4
  have finishAux_15 : SubmCardCond_7 := evalEqPow.finishAux_15 finishAux transfer finishAux_4 finishAux_3
  have finishAux_8 : PminInjectiveCond := evalEqPow.finishAux_8 finishAux arithAllDegreesForm_7
  have finishAux_11 : SubmTopCond := evalEqPow.finishAux_11 finishAux finishAux_4 finishAux_8
  have finishAux_2 : SubmLocCond_2 := evalEqPow.finishAux_2 finishAux transfer finishAux_4
  have finishAux_17 : SubmLocCond_4 := evalEqPow.finishAux_17
  have heightTransferHlocMon : SubgroupEquivCardCond := evalEqPow.heightTransferHlocMon finishAux transfer finishAux_17
  have finishAux_7 : SubgroupEquivCond := evalEqPow.finishAux_7 transfer heightTransferHlocMon
  have midpoint : PlaceMatrixCond := evalEqPow.midpoint
  have finishAux_5 : SubmCond_15 := evalEqPow.finishAux_5 finishAux_4 finishAux_3
  have finishAux_13 : MetricSpaceDistCond := evalEqPow.finishAux_13
  have finishAux_14 : CardMembershipCardCond := evalEqPow.finishAux_14
  have finishAux_16 : PrimesResCond := evalEqPow.finishAux_16 finishAux_18
  have finish : SubmSubgroupEquivCond := st.finish finishAux finishAux_9 finishAux_4 finishAux_3
  have liouvilleAux_54 : BaseLiftCond := st.liouvilleAux_54 finishAux finishAux_4 finishAux_3 finishAux_6 finish
  have liouvilleAux_50 : BddDeg := st.liouvilleAux_50 finishAux transfer finishAux_6 finishAux_5 finish
  have liouvilleAux_65 : ElimLogCond := st.liouvilleAux_65 finishAux arithAllDegreesForm_7 finishAux_4 finishAux_3 finishAux_6 finishAux_8
      finishAux_13 finish
  have liouvilleAux_70 : CardCond_9 := st.liouvilleAux_70 finishAux finishAux_9 finishAux_4 finishAux_3 finishAux_6
      finishAux_15 finish
  have liouvilleAux_47 : ElimLogCond_2 := st.liouvilleAux_47 finishAux finishAux_3 finishAux_6 finishAux_10 finish
  have liouvilleAux_53 : NumberFieldCond_7 := st.liouvilleAux_53 finrankFinrankPos_4
  have codeEquivFin : RankInjOnCond := st.codeEquivFin
  have liouvilleAux_68 : MatrixMatrixCondCond := st.liouvilleAux_68 codeEquivFin
  have swapAt : SubmIsUnitCond := st.swapAt finishAux_4 codeEquivFin
  have liouvilleAux_58 : TopBotCond_4 := st.liouvilleAux_58 finishAux_4 codeEquivFin
  have hflatCharZero : TopBotCond_3 := st.hflatCharZero finishAux_6
  have liouvilleAux_66 : SubmTopCond_3 := st.liouvilleAux_66 finishAux finishAux_11 codeEquivFin
  have liouvilleAux_69 : SubmTopCond_2 := st.liouvilleAux_69 finishAux arithAllDegreesForm_7 finishAux_3 finishAux_6 finishAux_12 finishAux_9
      swapAt liouvilleAux_66
  have liouvilleAux_31 : PrimesSubgroupEquivCond_2 := st.liouvilleAux_31
  have hMap_30 : TopBotCond_2 := st.hMap_30 finishAux arithAllDegreesForm_7 finishAux_4 finishAux_3 finishAux_6
      finishAux_12
    finishAux_9 finishAux_13 finish codeEquivFin liouvilleAux_58 liouvilleAux_66 liouvilleAux_69 liouvilleAux_31
  have liouvilleAux_64 : BoundedDegreeCond_5 := st.liouvilleAux_64 finishAux arithAllDegreesForm_7 finishAux_3 finishAux_6 finishAux_12
      finishAux_9 finish
    codeEquivFin swapAt liouvilleAux_66 liouvilleAux_69 liouvilleAux_31
  have liouvilleAux_51 : MatrixCondCond_2 := st.liouvilleAux_51 finishAux finishAux_3 finishAux_6 finish liouvilleAux_54 liouvilleAux_50
      codeEquivFin liouvilleAux_68
  have liouvilleAux_55 : BaseCardCond := st.liouvilleAux_55 arithAllDegreesForm_7 liouvilleAux_54 liouvilleAux_70 codeEquivFin hflatCharZero
      liouvilleAux_64 liouvilleAux_51
  have liouvilleAux_61 : LiftSingleCond := st.liouvilleAux_61 liouvilleAux_54 liouvilleAux_50 liouvilleAux_65 liouvilleAux_70 liouvilleAux_47
  have liouvilleAux_46 : CardMembershipBaseCond := st.liouvilleAux_46 liouvilleAux_54 liouvilleAux_61
  have liouvilleAux_62 : CardSubmEqCond := st.liouvilleAux_62 liouvilleAux_54 codeEquivFin hflatCharZero hMap_30 liouvilleAux_51
  have liouvilleAux_60 : SubmEqPhaseCond := st.liouvilleAux_60 liouvilleAux_62 liouvilleAux_55 liouvilleAux_51
  have liouvilleAux_56 : CardCond_17 := st.liouvilleAux_56 arithAllDegreesForm_7 codeEquivFin hflatCharZero liouvilleAux_64 liouvilleAux_55
      liouvilleAux_60
    liouvilleAux_51
  have arithCond : ArithCond_8 := st.arithCond transfer
  have liouvilleAux_2 : ArithCond_7 := st.liouvilleAux_2 finishAux transfer finishAux_4 finishAux_3 finishAux_2 arithCond
  have liouvilleAux_6 : DepMatrixDepCond := st.liouvilleAux_6
  have liouvilleAux_26 : SubmLocCond := st.liouvilleAux_26 finishAux finishAux_4 liouvilleAux_2 liouvilleAux_6
  have liouvilleAux_9 : DepCond_10 := st.liouvilleAux_9 liouvilleAux_2 liouvilleAux_6
  have liouvilleAux_5 : SubmCardCond_5 := st.liouvilleAux_5 finishAux_6
  have liouvilleAux_3 : FamDistCond := st.liouvilleAux_3 finishAux finishAux_9 finishAux_3 finishAux_12 arithCond
  have liouvilleAux_13 : PrimesLocCond := st.liouvilleAux_13
  have liouvilleAux_45 : StdSubmCond := st.liouvilleAux_45 finishAux finishAux_4 finishAux_3 finishAux_15 liouvilleAux_6
  have liouvilleAux_29 : SubmSubgroupEquivCond_3 := st.liouvilleAux_29 finishAux arithAllDegreesForm_7 finishAux_3 finishAux_11
  have liouvilleAux_17 : StdLogCond := st.liouvilleAux_17 finishAux arithAllDegreesForm_7 liouvilleAux_2 liouvilleAux_6 liouvilleAux_5 liouvilleAux_3 liouvilleAux_29
  have liouvilleAux_67 : SubmSubgroupEquivCond_2 := st.liouvilleAux_67 finishAux transfer finishAux_3 finishAux_5 arithCond
  have exMatDiagonal : BlockCopies := st.exMatDiagonal arithCond liouvilleAux_2 liouvilleAux_5 liouvilleAux_3 liouvilleAux_67
  have upperBound : PrimesSubCond_2 := st.upperBound
  have linearIndependentFintypeCardLe : PrimesSubgroupEquivCond := st.linearIndependentFintypeCardLe
  have liouvilleAux : DepCond_3 := st.liouvilleAux
  have liouvilleAux_38 : DepCond_4 := st.liouvilleAux_38 liouvilleAux
  have liouvilleAux_4 : DepCond_5 := st.liouvilleAux_4 finishAux_9 liouvilleAux
  have liouvilleAux_12 : DepCond_8 := st.liouvilleAux_12 finishAux_9 liouvilleAux liouvilleAux_4
  have liouvilleAux_41 : DepStdCond_4 := st.liouvilleAux_41 liouvilleAux liouvilleAux_45 liouvilleAux_26 exMatDiagonal
  have pointRep : DepStdCond := st.pointRep finishAux transfer liouvilleAux arithCond liouvilleAux_17
  have liouvilleAux_14 : DepPrimesCond := st.liouvilleAux_14 liouvilleAux liouvilleAux_13
  have liouvilleAux_15 : DepPrimesCond_4 := st.liouvilleAux_15 liouvilleAux liouvilleAux_4 liouvilleAux_2 liouvilleAux_5 liouvilleAux_3
      liouvilleAux_13 liouvilleAux_14
  have liouvilleAux_11 : DepPrimesCond_2 := st.liouvilleAux_11 finishAux liouvilleAux liouvilleAux_38 liouvilleAux_5
  have denDom : ExplicitInequalitiesCond := st.denDom midpoint liouvilleAux_4
  have liouvilleAux_16 : DepPrimesCond_5 := st.liouvilleAux_16 liouvilleAux_15 denDom
  have liouvilleAux_40 : DepPrimesCond_3 := st.liouvilleAux_40 finishAux_2 finishAux_7 arithCond liouvilleAux_15 liouvilleAux_11
      liouvilleAux_16
  have liouvilleAux_42 : DepPrimesCond_7 := st.liouvilleAux_42 liouvilleAux liouvilleAux_4 liouvilleAux_12 liouvilleAux_26 liouvilleAux_5 liouvilleAux_3
  have liouvilleAux_36 : DepPrimesCond_9 := st.liouvilleAux_36 liouvilleAux liouvilleAux_38 liouvilleAux_5 liouvilleAux_15
  have liouvilleAux_34 : DepPrimesCond_6 := st.liouvilleAux_34 liouvilleAux liouvilleAux_4 liouvilleAux_2 liouvilleAux_5 liouvilleAux_3
  have liouvilleAux_39 : DepPrimesCond_8 := st.liouvilleAux_39 liouvilleAux liouvilleAux_2 liouvilleAux_6 liouvilleAux_5 liouvilleAux_3
  have liouvilleAux_37 : DepPrimesCond_10 := st.liouvilleAux_37 liouvilleAux liouvilleAux_38 liouvilleAux_5
  have liouvilleAux_32 : DepSpecialisesElimCond := st.liouvilleAux_32 finishAux_4 liouvilleAux_6
  have liouvilleAux_19 : DepMatrixCond_3 := st.liouvilleAux_19 finishAux_2 liouvilleAux liouvilleAux_4 arithCond liouvilleAux_2
      liouvilleAux_5 liouvilleAux_3
  have liouvilleAux_33 : DepMatrixCond_4 := st.liouvilleAux_33 finishAux_2 arithCond liouvilleAux_2
  have liouvilleAux_22 : DepStdCond_5 := st.liouvilleAux_22 liouvilleAux liouvilleAux_4 liouvilleAux_45 liouvilleAux_2 liouvilleAux_5 liouvilleAux_3 arithCond
      liouvilleAux_33
  have liouvilleAux_20 : DepCond_7 := st.liouvilleAux_20 finishAux finishAux_4 finishAux_3 arithCond
  have liouvilleAux_35 : DepSubCond_2 := st.liouvilleAux_35 finishAux
  have liouvilleAux_8 : DepSubCond := st.liouvilleAux_8 finishAux liouvilleAux liouvilleAux_5 liouvilleAux_35
  have liouvilleAux_7 : DepSubgroupEquivCond := st.liouvilleAux_7 liouvilleAux_2 liouvilleAux_6 liouvilleAux_9 liouvilleAux_20 liouvilleAux_35
  have liouvilleAux_10 : DepForAllDataCond := st.liouvilleAux_10 finishAux liouvilleAux_32 liouvilleAux_8 liouvilleAux_7
  have liouvilleAux_21 : DepIntegralEqCond := st.liouvilleAux_21 finishAux_2 arithCond liouvilleAux_2 liouvilleAux_10 upperBound
  have corner : DepDist := st.corner finishAux_9 liouvilleAux liouvilleAux_2 liouvilleAux_6 liouvilleAux_5 liouvilleAux_3
  have liouvilleAux_23 : DepCond_9 := st.liouvilleAux_23 finishAux_2 arithCond liouvilleAux_6 liouvilleAux_10
  have liouvilleAux_27 : DepDepCondCond := st.liouvilleAux_27 liouvilleAux_6 liouvilleAux_8 liouvilleAux_7
  have congruence : ToBlocksCond := st.congruence arithAllDegreesForm_7 arithCond liouvilleAux_2 liouvilleAux_6 liouvilleAux_9 liouvilleAux_29
      liouvilleAux_19
    liouvilleAux_20 liouvilleAux_8 liouvilleAux_7
  have liouville : Liouville := st.liouville liouvilleAux liouvilleAux_2 liouvilleAux_6 liouvilleAux_9 liouvilleAux_5 liouvilleAux_3
      linearIndependentFintypeCardLe
    liouvilleAux_10 liouvilleAux_21 corner
  have reduction : NumRk := st.reduction finishAux arithAllDegreesForm_7 liouvilleAux liouvilleAux_5 liouvilleAux_8
      liouvilleAux_7
  have liouvilleAux_28 : OrderReductionHypothesesDepCond := st.liouvilleAux_28
  have othersAux : DepStdCond_2 := st.othersAux
  have liouvilleAux_24 : DepOrderReductionHypothesesCond := st.liouvilleAux_24 arithAllDegreesForm_7 liouvilleAux_28
  have liouvilleAux_25 : DepMatrixCond_2 := st.liouvilleAux_25 liouvilleAux_6
  have hPointRepEq : DepStdCond_3 := depFinrankBound liouvilleAux liouvilleAux_41 pointRep liouvilleAux_15
      liouvilleAux_40 liouvilleAux_42
    liouvilleAux_36 liouvilleAux_34 liouvilleAux_39 liouvilleAux_37
  have liouvilleAux_43 : StdOrderReductionHypothesesCond := st.liouvilleAux_43 liouvilleAux_28 othersAux liouvilleAux_25 hPointRepEq
      liouvilleAux_22
    liouvilleAux_23 liouvilleAux_27 congruence liouville reduction liouvilleAux_24
  have liouvilleAux_52 : NumberFieldLogFinrankCond_2 := st.liouvilleAux_52
  have liouvilleAux_18 : ContainsSpecialLinearCardCond_10 := st.liouvilleAux_18 finishAux_14
  have liouvilleAux_30 : LamExpCond := st.liouvilleAux_30
  have liouvilleAux_57 : SubmCond_19 := st.liouvilleAux_57 liouvilleAux_30
  have liouvilleAux_63 : SubmInsertRangeCond := st.liouvilleAux_63 finishAux_18 liouvilleAux_18 liouvilleAux_30
  have liouvilleAux_49 : SubmCond_21 := st.liouvilleAux_49 liouvilleAux_30 liouvilleAux_57 liouvilleAux_63 liouvilleAux_46
  have liouvilleAux_48 : LogFinrankSubmCond := st.liouvilleAux_48 arithAllDegreesForm_7 liouvilleAux_30
  have liouvilleAux_59 : LogFinrankSubmCond_2 := st.liouvilleAux_59 finishAux arithAllDegreesForm_7 finishAux_3 liouvilleAux_54 liouvilleAux_56 liouvilleAux_30
      liouvilleAux_57
    liouvilleAux_63 liouvilleAux_49
  intro F _ _ T s m J hyp one hJA
  obtain ⟨A₀, frob⟩ := arith
  obtain ⟨d₀⟩ := nonempDeg A₀
  obtain ⟨B, dg, elimA3⟩ := extend A₀ d₀ F frob
  obtain ⟨nm, n0, -, -⟩ := E.UFRep.powBoundAux_74 hyp
  obtain ⟨tol, V, U, p, j₀, t, par⟩ := liouvilleAux_52 F T.n m J n0 nm hJA
  obtain ⟨G⟩ := finishAux_19 F T.n (U ^ 13) n0
  obtain ⟨Ω⟩ := liouvilleAux_53 F
  obtain ⟨s₁, s₂⟩ := liouvilleAux_18 F _ _ _ _ _ _ _ _ G par
  obtain ⟨S₀, num, facBd, sizes, -, ξ, cont⟩ :=
      level d₀ T.n J t _ n0 par.level.1 par.level.2.1 par.level.2.2
    (fun z hz => ⟨(s₁ z hz).1, (s₁ z hz).2.1⟩) s₂
  let A : SmMask := ⟨F, A₀, d₀, B, dg⟩
  obtain ⟨S, pMemIdeal⟩ := finishAux_16 (A := A) S₀ ξ (bGt A) (S₀.hValueNonneg_3.trans num.zilberHeights.2.1) cont
  have pre : sm22 (A := A) S₀ S _ _ (100 * m ^ 3) V U p j₀ J t G Ω :=
      ⟨par, num, facBd, pMemIdeal, sizes, elimA3⟩
  exact liouvilleAux_43 (A := A) T (insertRangeSubm S (100 * m ^ 3) V U j₀ J t Ω) s m _
    ⟨liouvilleAux_48 pre, (liouvilleAux_59 pre).1, (liouvilleAux_59 pre).2⟩ hyp one rfl tol
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M51807 -/
/- 为消元与特化选取一致的次数界。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial Arithmetic.V.EffectiveForm
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond.LiftCond_6 (mvPolyAux_202 coeffEqAeval_2 mvPolyEqZero_11
  boundedDegreeMvPoly_12 sumEq_39 mvPolyAux_203 aevalEqSum_2
  mvPolyNeZero_9 actEqY)
open Fintype (card)
namespace CharZeroMvPolyCond_4
/-- 逐点定义matrixMvPoly_11。 -/
def matrixMvPoly_11 {ι κ : Type} [CommRing κ] (T : Finset ι) (q : ι → MvPolynomial ι κ) :
    Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι κ) :=
  Matrix.of fun i j => pderiv (j : ι) (q i)
/-- 以雅可比矩阵的伴随矩阵为系数，对各偏导数作线性组合。乘回原矩阵后，只留下对角线上的行列式。 -/
theorem derivationEqDet {ι κ : Type} [Fintype ι] [DecidableEq ι] [Field κ] (T : Finset ι)
    (q : ι → MvPolynomial ι κ) :
    ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι κ) (MvPolynomial ι κ),
      ∀ k j : {i // i ∉ T}, D k (q j) = if k = j then (matrixMvPoly_11 T q).det else 0 := by
  refine ⟨fun k => ∑ l, (matrixMvPoly_11 T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ,
      fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (matrixMvPoly_11 T q)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (matrixMvPoly_11 T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ) (q j) = _
  rw [← FunLike.coeAddMonoidHom_apply, map_sum, Finset.sum_apply]
  change (∑ l, (matrixMvPoly_11 T q).adjugate l k * (matrixMvPoly_11 T q) j l) = _
  simp_rw [mul_comm _ ((matrixMvPoly_11 T q) j _)]
  rw [h]
  simp [eq_comm]
/-- 逐点验证求值非零。 -/
theorem aevalNeZero_10 {ι κ K : Type} [Fintype ι] [DecidableEq ι] [Field κ] [Field K]
    [Algebra κ K]
    (T : Finset ι) (q : ι → MvPolynomial ι κ) (x : ι → K) (hx : AevalPderivCond T q x) :
    aeval x (matrixMvPoly_11 T q).det ≠ 0 := by
  intro hdetAux
  set M := (matrixMvPoly_11 T q).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← hdetAux, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, hv0Aux, hvAux⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → K := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [sumEq_39 T _ fun l hl => by simp [w, hl]]
    have hviCore := congrFun hvAux ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, matrixMvPoly_11, Matrix.of_apply,
      Pi.zero_apply] at hviCore
    rw [← hviCore]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine hv0Aux (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this
/-- 定义iteratedPreimage的取值规则。 -/
def iteratedPreimage {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ)
    (h : MvPolynomial (π ⊕ ι) ℤ) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr none => h
  | .inr (some t) => X (.inr t)
/-- 以乘积定义mvPolyAux_417。 -/
def mvPolyAux_417 {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ)
    (h : MvPolynomial (π ⊕ ι) ℤ) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) : MvPolynomial (π ⊕ ι) ℤ :=
  ∏ j, iteratedPreimage T ρ h j ^ (β j : ℕ)
/-- 化简后证明BddDegA。 -/
theorem boundedDegreeNotMemMvPoly {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) {g D : ℕ} (hg : 1 ≤ g)
    (hρ : ∀ i, BddDegA g (ρ i)) (hh : BddDegA g h) (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    BddDegA (card ({i // i ∉ T} ⊕ Option T) * (D * g)) (mvPolyAux_417 T ρ h β) := by
  have hgen : ∀ j, BddDegA g (iteratedPreimage T ρ h j) := by
    rintro (i | _ | t)
    · exact hρ i
    · exact hh
    · exact PolyBounds.boundedDegree hg (PolyBounds.boundedDegreeMvPoly _)
  have := PolyBounds.boundedDegreeMembership_3 Finset.univ (fun j => iteratedPreimage T ρ h j ^ (β j : ℕ)) fun j _ =>
    PolyBounds.boundedDegree (Nat.mul_le_mul_right g (Nat.lt_succ_iff.1 (β j).2))
      (PolyBounds.boundedDegree_4 (hgen j) (β j : ℕ))
  simpa [mvPolyAux_417] using this
/-- 化简后证明subst恒等式。 -/
theorem mvPolyEqElim {π ι κ : Type} [Fintype ι] [DecidableEq ι] [CommRing κ] (p : π → κ)
    (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    subst p (mvPolyAux_417 T ρ h β) = ∏ j, Sum.elim (fun i : {i // i ∉ T} => subst p (ρ i))
      (fun o : Option T => o.elim (subst p h) fun t => X (t : ι)) j ^ (β j : ℕ) := by
  simp only [subst, mvPolyAux_417, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases j with i | _ | t <;> simp [iteratedPreimage]
/-- 以求和定义hNeBoundedDegree。 -/
def hNeBoundedDegree {π J : Type} [Fintype J] [DecidableEq J] {D : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) :
    MvPolynomial (π ⊕ J) ℤ :=
  ∑ β, rename Sum.inl (y β) * ∏ j, X (Sum.inr j) ^ (β j : ℕ)
/-- 化简后证明BddDegA。 -/
theorem boundedDegreeCard_7 {π J : Type} [Fintype J] [DecidableEq J] {D b : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) (hy : ∀ β, BddDegA b (y β)) :
    BddDegA (b + card J * D + card (J → Fin (D + 1))) (hNeBoundedDegree y) := by
  have hmonAux : ∀ β : J → Fin (D + 1), BddDegA (card J * D) (∏ j, X (Sum.inr j) ^ (β j : ℕ) :
      MvPolynomial (π ⊕ J) ℤ) := by
    intro β
    have := PolyBounds.boundedDegreeMembership_3 (σ := π ⊕ J) Finset.univ
        (fun j => X (Sum.inr j) ^ (β j : ℕ)) fun j _ =>
      PolyBounds.boundedDegree (by simpa using Nat.lt_succ_iff.1 (β j).2)
        (PolyBounds.boundedDegree_4 (PolyBounds.boundedDegreeMvPoly (Sum.inr j : π ⊕ J)) (β j : ℕ))
    simpa using this
  have := PolyBounds.boundedDegreeMembership_2 Finset.univ
    (fun β => rename Sum.inl (y β) * ∏ j, X (Sum.inr j) ^ (β j : ℕ) :
      (J → Fin (D + 1)) → MvPolynomial (π ⊕ J) ℤ)
    fun β _ => PolyBounds.boundedDegree_3 (PolyBounds.boundedDegreeRename (hy β) _) (hmonAux β)
  simpa [hNeBoundedDegree] using this
/-- 改写后证明subst恒等式。 -/
theorem mvPolyEq_153 {π J κ : Type} [Fintype J] [DecidableEq J] [CommRing κ] (p : π → κ) {D : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) :
    subst p (hNeBoundedDegree y) = mvPolyAux_203 fun β => aeval p (y β) := by
  rw [← aeval_X_left_apply (mvPolyAux_203 _), aevalEqSum_2]
  simp only [hNeBoundedDegree, map_sum, map_mul, map_prod, map_pow, subst, aeval_rename, aeval_X,
      Function.comp_def,
    Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Algebra.smul_def]
  congr 1
  exact aeval_algebraMap_apply (MvPolynomial J κ) p (y β)
/-- 逐点定义zMod8。 -/
def zMod8 {π N O : Type} : π ⊕ (N ⊕ O) → N ⊕ (π ⊕ O) :=
  Sum.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun o => .inr (.inr o))
/-- 由sumAlgEquiv构造mvPolyAux_372。 -/
def mvPolyAux_372 {π N O : Type} (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ) (β : N →₀ ℕ) :
    MvPolynomial (π ⊕ O) ℤ :=
  (sumAlgEquiv ℤ N (π ⊕ O) (rename zMod8 V)).coeff β
/-- 用归纳法证明求值恒等式。 -/
theorem aevalEqSumAlgEquiv {π N O κ : Type} [CommRing κ] (p : π → κ)
    (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ) :
    map (aeval (Sum.elim (fun k => C (p k)) X) :
        MvPolynomial (π ⊕ O) ℤ →ₐ[ℤ] MvPolynomial O κ).toRingHom
      (sumAlgEquiv ℤ N (π ⊕ O) (rename zMod8 V)) = sumAlgEquiv κ N O (subst p V) := by
  induction V using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add P Q hP hQ =>
    simp only [subst, map_add] at hP hQ ⊢
    rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul] at hP ⊢
    rw [hP]
    congr 1
    rcases v with k | j | o <;> simp [zMod8]
/-- 改写后证明subst恒等式。 -/
theorem mvPolyEqSumAlgEquiv {π N O κ : Type} [CommRing κ] (p : π → κ)
    (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ)
    (β : N →₀ ℕ) : subst p (mvPolyAux_372 V β) = (sumAlgEquiv κ N O (subst p V)).coeff β := by
  rw [← aevalEqSumAlgEquiv, coeff_map]
  rfl
/-- 用归纳法证明求值恒等式。 -/
theorem evalEqAeval_2 {N R ι κ : Type} [CommRing κ] (z : N → MvPolynomial ι κ)
    (s : R → MvPolynomial ι κ) (W : MvPolynomial (N ⊕ R) κ) :
    eval z (map (aeval s).toRingHom (sumAlgEquiv κ N R W)) = aeval (Sum.elim z s) W := by
  induction W using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P n hP =>
    simp only [map_mul, hP]
    congr 1
    rcases n with n | r <;> simp
/-- 改写后证明所需的β存在。 -/
theorem sumAlgEquivNeAeval {ι κ K O : Type} [Fintype ι] [DecidableEq ι] [Field κ] [Field K]
    [CharZero K]
    [Algebra κ K] (T : Finset ι) (q : ι → MvPolynomial ι κ) (x : ι → K) (s : O → MvPolynomial ι κ)
    (hx : AevalPderivCond T q x) (W : MvPolynomial ({i // i ∉ T} ⊕ O) κ) (hPolyGtAlgebraMap : W ≠ 0)
    (hW : aeval (Sum.elim (fun j : {i // i ∉ T} => q j) s) W = 0) :
    ∃ β, (sumAlgEquiv κ _ O W).coeff β ≠ 0 ∧
      aeval (fun o => aeval x (s o)) ((sumAlgEquiv κ _ O W).coeff β) = 0 := by
  set W' := sumAlgEquiv κ {i // i ∉ T} O W with hW'
  have hNeA : W' ≠ 0 := fun h => hPolyGtAlgebraMap ((sumAlgEquiv κ _ _).injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ, hminAux⟩ := W'.support.exists_min_image Finsupp.degree (support_nonempty.2 hNeA)
  obtain ⟨KillKillData, hDr⟩ := derivationEqDet T q
  have key := Arithmetic.VariantsCore.ComputableNumberFieldCond.CardAbs.absurdMemSupportIff (MvPolynomial ι κ) K {i // i ∉ T}
    (aeval x).toRingHom (fun j => q j) (matrixMvPoly_11 T q).det KillKillData (map (aeval s).toRingHom W') β
    (fun j => hx.1 j j.2) (aevalNeZero_10 T q x hx) hDr
    (by rw [hW', evalEqAeval_2]; exact hW)
        (fun β' hβ' => hminAux β' (support_map_subset _ _ hβ'))
  refine ⟨β, mem_support_iff.1 hβ, ?_⟩
  rw [coeff_map] at key
  change aeval x (aeval s (W'.coeff β)) = 0 at key
  rw [← AlgHom.comp_apply, comp_aeval] at key
  exact key
/-- 由多项式不等式推出幂的上界。 -/
theorem cardLePow {a g m D : ℕ} {G G' : ℕ → ℕ} (hS : MatIsSymmCases a G G') (hm : m ≤ 2 * a)
    (hD : D = ((m + 1) * (g + 1) + 1) ^ m) :
    G ((D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1))) + (m + 1) * D + (D + 1) ^ (m + 1) ≤ G' g := by
  obtain ⟨⟨hmono, hcastAux⟩, hitAux⟩ := hS
  have hpowA : ∀ b x e, x ≤ a + b + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G b := fun b x e hx he =>
    ((Nat.pow_le_pow_left hx e).trans (Nat.pow_le_pow_right (by omega) he)).trans (hcastAux b)
  have hself : ∀ b, 2 * b + 2 ≤ G b := fun b => by
    have := hpowA b (a + b + 2) 2 le_rfl (by nlinarith)
    nlinarith
  have hL2 : (m + 1) * (g + 1) + 1 ≤ (a + g + 2) ^ 2 := by
    have : (m + 1) * (g + 1) ≤ (2 * a + 1) * (g + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hclosedAux_2 : D ≤ G g := by
    rw [hD]
    calc ((m + 1) * (g + 1) + 1) ^ m ≤ ((a + g + 2) ^ 2) ^ m := Nat.pow_le_pow_left hL2 m
      _ = (a + g + 2) ^ (2 * m) := by rw [← pow_mul]
      _ ≤ G g := hpowA g _ _ le_rfl (by nlinarith)
  have hM1 : a + g + 2 ≤ G g := by simpa using hpowA g (a + g + 2) 1 le_rfl (by nlinarith)
  set M := G g with hM
  set L := a + M + 2 with hL
  have hD1 : D + 1 ≤ L := by omega
  have hm1 : m + 1 ≤ L := by omega
  have hg1 : g + 1 ≤ L := by omega
  have h1 : (D + 1) ^ (m + 1) ≤ L ^ (2 * a + 1) :=
    (Nat.pow_le_pow_left hD1 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (m + 1) * (D * (g + 1)) ≤ L ^ 3 := by
    calc (m + 1) * (D * (g + 1)) ≤ L * (L * L) := Nat.mul_le_mul hm1 (Nat.mul_le_mul (by omega) hg1)
      _ = L ^ 3 := by ring
  have h3 : L ^ (2 * a + 1) + L ^ 3 ≤ L ^ (2 * a + 4) := by
    have hA : L ^ (2 * a + 1) ≤ L ^ (2 * a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have hB : L ^ 3 ≤ L ^ (2 * a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    calc L ^ (2 * a + 1) + L ^ 3 ≤ 2 * L ^ (2 * a + 3) := by omega
      _ ≤ L * L ^ (2 * a + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = L ^ (2 * a + 4) := by ring
  have hg₁ : (D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1)) ≤ G M :=
    ((Nat.add_le_add h1 h2).trans h3).trans (hpowA M L _ le_rfl (by nlinarith))
  have hGLeMul : G M ≤ G (G M) := by have := hself (G M); omega
  have finsuppSingle_53 : (m + 1) * D ≤ (m + 1) * (D * (g + 1)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have h4 : G ((D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1))) + (m + 1) * D + (D + 1) ^ (m + 1) ≤
      G^[4] g := by
    have hG2Core := hmono hg₁
    have := hself (G (G M))
    change _ ≤ G (G (G M))
    omega
  have hidAux : id ≤ G := fun b => by have := hself b; simp only [id]; omega
  exact h4.trans ((Function.monotone_iterate_of_id_le hidAux (show 4 ≤ 9 by norm_num) g).trans (hitAux g))
end CharZeroMvPolyCond_4
open CharZeroMvPolyCond_4 in
/-- 逐点验证LangCond_4。 -/
theorem hcardBoundedDegree : LangCond_4 := by
  classical
  intro a G G' hS hK g κ K π ι _ _ _ _ _ p T ρ h x hcard hρ hh hx
  have hOneBound_25 : ∀ i, BddDegA (g + 1) (ρ i) := fun i => PolyBounds.boundedDegree (Nat.le_succ g) (hρ i)
  have hh₀ : BddDegA (g + 1) h := PolyBounds.boundedDegree (Nat.le_succ g) hh
  have hJA : card ({i // i ∉ T} ⊕ Option T) = card ι + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
    have := T.card_le_univ
    omega
  set D := ((card ι + 1) * (g + 1) + 1) ^ card ι with hD
  set n := (card ι + 1) * (D * (g + 1)) with hn
  have hbdAux : ∀ β : {i // i ∉ T} ⊕ Option T → Fin (D + 1), BddDegA n (mvPolyAux_417 T ρ h β) :=
      fun β => by
    simpa [hJA] using boundedDegreeNotMemMvPoly T ρ h (Nat.le_add_left 1 g) hOneBound_25 hh₀ β
  set A : (ι →₀ ℕ) → ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → MvPolynomial π ℤ :=
    fun m β => (mvPolyAux_202 (mvPolyAux_417 T ρ h β)).coeff m with hA
  have hAevalEqMvPoly_3 : ∀ m β, aeval p (A m β) = (subst p (mvPolyAux_417 T ρ h β)).coeff m :=
    fun m β => (coeffEqAeval_2 _ _ _).symm
  have hcountA : card (ι → Fin (n + 1)) < card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, hJA]
    have hle : n + 1 ≤ ((card ι + 1) * (g + 1) + 1) * (D + 1) := by
      calc n + 1 ≤ (card ι + 1) * (D * (g + 1)) + ((card ι + 1) * (g + 1) + D + 1) := by omega
        _ = ((card ι + 1) * (g + 1) + 1) * (D + 1) := by ring
    calc (n + 1) ^ card ι ≤ (((card ι + 1) * (g + 1) + 1) * (D + 1)) ^ card ι :=
          Nat.pow_le_pow_left hle _
      _ = D * (D + 1) ^ card ι := by rw [mul_pow]
      _ < (D + 1) * (D + 1) ^ card ι := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D)
          (by positivity)
      _ = (D + 1) ^ (card ι + 1) := by rw [pow_succ']
  obtain ⟨a₀, ha₀, hInfinitePlaceEqLog⟩ := actEqY (fun β => subst p (mvPolyAux_417 T ρ h β)) n
    (fun β m i hi => by rw [coeffEqAeval_2, mvPolyEqZero_11 _ m i ((hbdAux β).1.trans_lt hi),
                          map_zero])
    hcountA
  have hex : ∃ y : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → κ, y ≠ 0 ∧
      ∀ m, ∑ β, aeval p (A m β) * y β = 0 := by
    refine ⟨a₀, ha₀, fun m => ?_⟩
    have := congrArg (fun P : MvPolynomial ι κ => P.coeff m) hInfinitePlaceEqLog
    rw [coeff_sum] at this
    have h0 : (0 : MvPolynomial ι κ).coeff m = 0 := by simp
    rw [h0] at this
    rw [← this]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, hAevalEqMvPoly_3, mul_comm]
  obtain ⟨y, hyb, ⟨β₀, hβ₀⟩, hEval6⟩ :=
    hK (card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) + n) κ π (ι →₀ ℕ) _ p A (Nat.le_add_right _ _)
      (fun m β => PolyBounds.boundedDegree (Nat.le_add_left _ _)
          (boundedDegreeMvPoly_12 (hbdAux β) m)) hex
  have hsum : ∑ β, aeval p (y β) • subst p (mvPolyAux_417 T ρ h β) = 0 := by
    ext m
    rw [coeff_sum]
    refine (?_ : _ = (0 : κ)).trans (by simp)
    rw [← hEval6 m]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, hAevalEqMvPoly_3, mul_comm]
  have hPolyGtAlgebraMap : subst p (hNeBoundedDegree y) ≠ 0 := by
    rw [mvPolyEq_153]
    exact mvPolyNeZero_9 fun h0 => hβ₀ (congrFun h0 β₀)
  have hAevalGt_5 : aeval (Sum.elim (fun j : {i // i ∉ T} => subst p (ρ j))
      fun o : Option T => o.elim (subst p h) fun t => X (t : ι)) (subst p (hNeBoundedDegree y)) = 0 := by
    rw [mvPolyEq_153, aevalEqSum_2, ← hsum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [mvPolyEqElim]
  obtain ⟨β, hH0, hSumElim⟩ := sumAlgEquivNeAeval T (fun i => subst p (ρ i)) x _ hx _ hPolyGtAlgebraMap hAevalGt_5
  refine ⟨mvPolyAux_372 (hNeBoundedDegree y) β, ?_, ?_, ?_⟩
  · have htLeRk := cardLePow hS hcard hD
    have hb := PolyBounds.boundedDegreeSumAlgEquiv
      (PolyBounds.boundedDegreeRename (boundedDegreeCard_7 y hyb) zMod8) β
    refine PolyBounds.boundedDegree ?_ hb
    simp only [Fintype.card_fun, Fintype.card_fin, hJA] at htLeRk ⊢
    exact htLeRk
  · rw [mvPolyEqSumAlgEquiv]
    exact hH0
  · have hptAux : (fun o : Option T => o.elim (aeval x (subst p h)) fun t => x t) =
        fun o => aeval x (o.elim (subst p h) fun t => X (t : ι)) := by
      funext o
      cases o <;> simp
    rw [mvPolyEqSumAlgEquiv, hptAux]
    exact hSumElim
end Arithmetic.V.SubIffFam
end
end
end
