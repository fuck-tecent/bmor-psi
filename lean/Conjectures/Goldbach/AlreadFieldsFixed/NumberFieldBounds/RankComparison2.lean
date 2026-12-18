import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.SuccessiveDistances
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.GaussianLimits4
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldVanishing
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.LatticeRules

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

/-! 以显式误差比较子模格的秩与维特多项式空间的相对维数。 迭代多项式的消失条件，寻找使零空间中各式同时消失的素数。 沿超滤子缩放高斯几何，在极限中比较距离、表示和坐标条件。 -/

/- P.M19009 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem
open APF APF.PPM.WCP MvPolynomial

variable [CardAbs]

namespace DivLeDivOfNonnegLeftHQTheory

theorem valueEqZero_128 : intHt 0 = 0 := by simp [intHt]

theorem logBound_44 (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    intHt (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have hALeB : (a:ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ ((B:ℝ) + 2) * (k + 1) := by nlinarith
  have diffExp : 0 ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_nonneg h1
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B:ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)]
    nlinarith
  have h2 : intHt (a : ℤ) ≤ Real.log (((B:ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  nlinarith

theorem valEqZero23 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
    (hL : toAffPt2 ι κ φ n s k) (hk : 1 ≤ k) :
    (24 : ℝ) ≤ CardAbs.sz k ∧ 2 / (CardAbs.sz k : ℝ) ≤ eCImpl k / k ∧ eCImpl k / k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((gBA (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤
        eCImpl k / k * CardAbs.sz k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk3 : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : eCImpl k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold eCImpl; ring
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have zModCastHom_3 : 24 * (k:ℝ) ^ 3 ≤ CardAbs.sz k := by
    exact_mod_cast (show 24 * k ^ 3 ≤ CardAbs.sz k by have := CardAbs.facBd k; omega)
  refine ⟨by nlinarith, ?_, ?_, hL.log⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith

theorem hasDerivAtGtAeval {a τ t e R J : ℝ} (hJA : 0 ≤ J) (ha : a ≤ τ * J) (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J := by
  have h := mul_le_mul_of_nonneg_right (show τ ≤ t - 1 / R by linarith) hJA
  linarith

theorem arrEq {a t R J : ℝ} (ht : t = 1) (hJA : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 hJA
  nlinarith

theorem mulBoundAux_16 {a t R J : ℝ} (ht : t = 1) (hJA : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 hJA
  nlinarith

theorem intermediateFieldBound {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hR : 0 < R) (hJA : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hQ
  nlinarith

/-- 逐步推得 Q * a ≤ J。 -/
theorem valuationBound_18 {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L) (hQ' : (Q + 1) * R ≤ Q')
    (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (hJA : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have hIdealEqPosOfNeZero : 0 < R := by linarith
  have hJ0Aux : 0 ≤ J := by nlinarith
  have hLtOfLtOfLeEq_12 : 0 < Q' := by nlinarith
  have h1 : Q / Q' ≤ 1 / R := by rw [div_le_div_iff₀ hLtOfLtOfLeEq_12 hIdealEqPosOfNeZero]; nlinarith
  have h1Impl : Q * (J / Q') ≤ J / R := by
    have := mul_le_mul_of_nonneg_right h1 hJ0Aux
    calc Q * (J / Q') = Q / Q' * J := by ring
      _ ≤ 1 / R * J := this
      _ = J / R := by ring
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left hJ0Aux (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hQ
  have h5 := mul_le_mul_of_nonneg_left ha hQ
  have h6Aux : Q * R ≤ J := by nlinarith
  nlinarith

end DivLeDivOfNonnegLeftHQTheory

end Arithmetic.ConstTuple.RuleSystem

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem
open APF APF.PPM.WCP MvPolynomial

variable [CardAbs]

section arith

theorem factorialBoundLe (k : ℕ) : 2 ≤ CardAbs.sz k := by have := CardAbs.facBd k; omega

theorem powBoundAux_271 (k : ℕ) : 36 * k ^ 3 ≤ CardAbs.sz k := by have := CardAbs.facBd k; omega

private theorem arithmeticConstantTupleLt (k : ℕ) : (0 : ℝ) < CardAbs.sz k := by
  have := factorialBoundLe k
  exact_mod_cast (show 0 < CardAbs.sz k by omega)

theorem mulBoundAux_62 {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / CardAbs.sz k ≤ eCImpl k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ CardAbs.sz k := by exact_mod_cast powBoundAux_271 k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hIdealEqPosOfNeZero := arithmeticConstantTupleLt k
  have hk2Aux : (0 : ℝ) < 12 * (k : ℝ) ^ 2 := by positivity
  rw [eCImpl, div_le_div_iff₀ hIdealEqPosOfNeZero hk2Aux]
  nlinarith

theorem valuePos_58 {k : ℕ} (s : ℕ) (hk : 0 < k) : 0 < intermediateFieldAux_2 k s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < mvPolyGt k := by unfold mvPolyGt; positivity
  have he : 0 < eCImpl k := by unfold eCImpl; positivity
  have hc : 0 < mvPolyBound k s 1 := by
    unfold mvPolyBound
    rw [ite_eq_right one_ne_zero]
    positivity
  unfold intermediateFieldAux_2
  positivity

end arith

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem oneBound_99 (x : CardZModCond ι φ s k) (l : ι) : (maxSubgroup x l : ℝ) ≤ 1 := by
  have h2 := factorialBoundLe k
  have hx : (x.1 l : ℕ) < CardAbs.sz k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ CardAbs.sz k := max_le h2 hx.le
  simp only [maxSubgroup, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (arithmeticConstantTupleLt k)]
  exact_mod_cast hle

private theorem subgroupLeOne (x : CardZModCond ι φ s k) (l : sgA ι κ φ s) : (subgroupAux_14 x l : ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact oneBound_99 x l
  · simp [subgroupAux_14]
  · simp [subgroupAux_14]
  · exact oneBound_99 x l
  · simp [subgroupAux_14]

theorem inlEq_20 (x : CardZModCond ι φ s k) (i : Fin s) (l : ι) : (subgroupAux_25 κ x i (.inl l) : ℝ) = maxSubgroup x l := by
  have hT : (Sum.inl l : sgA ι κ φ s) ∈ subgroupAux_10 κ i := by simp [subgroupAux_10]
  simp only [subgroupAux_25, hT, ↓reduceIte]
  rfl

theorem reduceIteLe (x : CardZModCond ι φ s k) (i : Fin s) (l : sgA ι κ φ s) :
    (subgroupAux_25 κ x i l : ℝ) ≤ valLtOne2 (subgroupAux_10 κ i) l := by
  by_cases h : l ∈ subgroupAux_10 κ i
  · simp only [subgroupAux_25, valLtOne2, h, ↓reduceIte]
    exact subgroupLeOne x l
  · simp [subgroupAux_25, valLtOne2, h]

theorem addEq_154 {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : ProjH dep) :
    idlEqP p (fun l => τ l + c) b = idlEqP p τ b + c * idlEqP p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb =>
    rw [mLeAdd, mLeAdd, mLeAdd, ha, hb]; ring
  | single v e =>
    simp only [idlEqP, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

omit [Fact p.Prime] in
theorem injectiveAux_53 : Function.Injective (elimInrSubgroup (ι := ι) (κ := κ) (φ := φ) (s := s) n) := by
  intro v w h
  have h' := congrArg (fun u : inrE (subgroupAux_11 ι κ φ n s) => u.1) h
  simp only [elimInrSubgroup, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

theorem finsuppMapDomain_2 (ω : sgA ι κ φ s → ℝ) (b : ProjH (fun _ : ι => n)) :
    idlEqP p ω (Finsupp.mapDomain (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n) b) =
            idlEqP p (fun l => ω (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb => rw [Finsupp.mapDomain_add, mLeAdd, mLeAdd, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [idlEqP, Finsupp.weight_single]
    rfl

theorem supEq_9 {ω : sgA ι κ φ s → ℝ} {γ : ℝ} {P : psIdl (ResGeo.PFC p) (fun _ : ι => n)}
    (h : P ∈ smDep p _ (ResGeo.PFC p) (fun l => ω (.inl l)) γ) :
    supId (κ := κ) (φ := φ) (s := s) p n P ∈ smDep p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) ω γ := by
  classical
  refine depIffSupp.2 fun a ha => ?_
  change a ∈ (rename (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective injectiveAux_53] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [finsuppMapDomain_2]
  exact depIffSupp.1 h b hb

theorem prodMemDep {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ} {γ : ℝ} :
    ∀ (m : ℕ) (Q : Fin m → psIdl K dep), (∀ a, Q a ∈ smDep p dep K ω γ) → ∏ a, Q a ∈ smDep p dep K ω (m * γ)
  | 0, Q, _ => by
    rw [Fin.prod_univ_zero]
    simpa using powDep (Submodule.zero_mem (smDep p dep K ω γ)) 0
  | m + 1, Q, h => by
    rw [Fin.prod_univ_succ]
    have hh := mulDep (h 0) (prodMemDep m (fun a => Q a.succ) fun a => h a.succ)
    have e : ((m + 1 : ℕ) : ℝ) * γ = γ + m * γ := by push_cast; ring
    rw [e]
    exact hh

end

/-- 清除分母后证明条件 CardPrimeCond_2。 -/
theorem ltOfLtOfLeUnfold : CardPrimeCond_2 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N elimSym_2 hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have hValueEqZero_15 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, hAevalNeZero_6⟩ := elimSym_2
  have hUnfoldEq_8 : 0 ≤ subEvalEq x i := by unfold subEvalEq; positivity
  have hExpEq_2 := mulBoundAux_62 hk
  have he : 0 ≤ eCImpl k := by unfold eCImpl; positivity
  have hfac : ∀ a, supId (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      smDep p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (fun l => (subgroupAux_25 κ x i l : ℝ)) (subEvalEq x i) := by
    intro a
    apply supEq_9
    refine depIffSupp.2 fun b hb => ?_
    have h1 : idlEqP p 1 b ≤ k := depIffSupp.1 (hP a).1 b hb
    have h2 : idlEqP p τ b ≤ γ i := depIffSupp.1 (hP a).2 b hb
    have hc : 0 ≤ eCImpl k / k + 3 / CardAbs.sz k := by unfold eCImpl; positivity
    have h3 : (eCImpl k / k + 3 / CardAbs.sz k) * idlEqP p 1 b ≤ (eCImpl k / k + 3 / CardAbs.sz k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have lamAux_86 : eCImpl k / k * k = eCImpl k := by field_simp
    have lamAux_87 : 3 / (CardAbs.sz k : ℝ) * k = 3 * k / CardAbs.sz k := by ring
    have h4 : (eCImpl k / k + 3 / CardAbs.sz k) * k = eCImpl k + 3 * k / CardAbs.sz k := by rw [add_mul, lamAux_86, lamAux_87]
    have h5 := hAevalNeZero_6 i
    have key : idlEqP p (fun l => τ l + (eCImpl k / k + 3 / CardAbs.sz k)) b ≤ subEvalEq x i := by
      rw [addEq_154]
      linarith
    refine (suppLeSumLe (fun l => ?_) b).trans key
    show (subgroupAux_25 κ x i (.inl l) : ℝ) ≤ _
    rw [inlEq_20]
    linarith [(hfτ l).2]
  have hprodA := prodMemDep m (fun a => supId (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := SuppWt.qMemDep2 (reduceIteLe (κ := κ) x i) le_rfl hR
  have hmul := mulDep hprodA hR'
  have hθ := valuePos_58 s hk
  have hNpos : 0 < N := lt_of_lt_of_le (arithmeticConstantTupleLt k) hN
  have hmgAux := mul_le_mul_of_nonneg_right hm hUnfoldEq_8
  have hNBound_7 := mul_pos hθ hNpos
  refine depIffSupp4.2 fun a ha => ?_
  have hd := depIffSupp.1 hmul a ha
  unfold intermediateFieldAux_14
  nlinarith

end Arithmetic.ConstTuple.RuleSystem

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem

variable [CardAbs]

theorem powBoundAux_257 (k : ℕ) : 100 * k ^ 3 ≤ CardAbs.sz k := by have := CardAbs.facBd k; omega

/-- 用多项式估计证明 0 < mvPolyBound k s j 等条件。 -/
theorem powPos_5 (k s j : ℕ) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    0 < mvPolyBound k s j ∧ 0 ≤ mvPolyBound k s (j - 1) ∧ mvPolyBound k s (j - 1) ≤ mvPolyBound k s j * (1 / (12 * (k : ℝ) ^ 4)) ∧
      0 ≤ intermediateFieldAux_2 k s ∧ intermediateFieldAux_2 k s ≤ mvPolyBound k s j * (1 / (12 * (k : ℝ) ^ 4)) / 20 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hq : 0 < 1 / (4 * mvPolyGt k) := by
    unfold mvPolyGt; apply one_div_pos.mpr; nlinarith
  have hr : eCImpl k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold eCImpl; ring
  have h12 : (0 : ℝ) < 12 * (k : ℝ) ^ 4 := mul_pos (by norm_num) (pow_pos hK0 4)
  have hr0 : 0 < 1 / (12 * (k : ℝ) ^ 4) := one_div_pos.mpr h12
  have hr1 : 1 / (12 * (k : ℝ) ^ 4) ≤ 1 := by
    rw [div_le_one h12]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
    linarith
  have hcj : mvPolyBound k s j = 1 / (4 * mvPolyGt k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - j) := by
    unfold mvPolyBound; rw [ite_eq_right (by omega), hr]
  have hc1 : mvPolyBound k s 1 = 1 / (4 * mvPolyGt k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - 1) := by
    unfold mvPolyBound; rw [ite_eq_right (by omega), hr]
  have hcpos : 0 < mvPolyBound k s j := by rw [hcj]; exact mul_pos hq (pow_pos hr0 _)
  have hMulPosEq_3 : 0 < mvPolyBound k s 1 := by rw [hc1]; exact mul_pos hq (pow_pos hr0 _)
  have hprev : 0 ≤ mvPolyBound k s (j - 1) ∧ mvPolyBound k s (j - 1) ≤ mvPolyBound k s j * (1 / (12 * (k : ℝ) ^ 4)) := by
    rcases Nat.lt_or_ge 1 j with h | h
    · have hc' : mvPolyBound k s (j - 1) = 1 / (4 * mvPolyGt k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - (j - 1)) := by
        unfold mvPolyBound; rw [ite_eq_right (by omega), hr]
      have hsj : s - (j - 1) = s - j + 1 := by omega
      rw [hc', hsj, pow_succ, hcj]
      exact ⟨mul_nonneg hq.le (mul_nonneg (pow_nonneg hr0.le _) hr0.le), le_of_eq (by ring)⟩
    · have h0 : mvPolyBound k s (j - 1) = 0 := by
        have : j - 1 = 0 := by omega
        rw [this]; unfold mvPolyBound; simp
      rw [h0]
      exact ⟨le_refl 0, mul_nonneg hcpos.le hr0.le⟩
  have intermediateFieldAdjoin_53 : intermediateFieldAux_2 k s = mvPolyBound k s 1 * (1 / (12 * (k : ℝ) ^ 4)) / 20 := by
    unfold intermediateFieldAux_2; rw [← hr]; ring
  have hValEq_20 : mvPolyBound k s 1 ≤ mvPolyBound k s j := by
    rw [hc1, hcj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (by omega)) hq.le
  refine ⟨hcpos, hprev.1, hprev.2, ?_, ?_⟩
  · rw [intermediateFieldAdjoin_53]; exact div_nonneg (mul_nonneg hMulPosEq_3.le hr0.le) (by norm_num)
  · rw [intermediateFieldAdjoin_53]
    have := mul_le_mul_of_nonneg_right hValEq_20 hr0.le
    linarith

/-- 以 S 为上界。 -/
theorem addLeS_2 (K R w c e c1 polyMvP mu ga placeMaxMembership S : ℝ) (hK : 1 ≤ K) (hR : 100 * K ^ 3 ≤ R) (hw : 0 ≤ w)
    (hc : c = 12 * K ^ 4 * w) (he : e = 1 / (12 * K ^ 2)) (hC1Nonneg : 0 ≤ c1) (hc1 : c1 ≤ w)
    (hValueNonneg_62 : 0 ≤ polyMvP) (intermediateFieldAdjoin_53 : polyMvP ≤ w / 20) (hmuImpl : mu ≤ (1 + 2 * K) * polyMvP) (hGaNonneg : 0 ≤ ga)
    (hga : ga ≤ K ^ 2 / 4) (hAddBound_25 : placeMaxMembership ≤ ga + 2 * e + 1 / R)
    (hS : (c - 2 * c1 - 4 * polyMvP) * (ga + 1 / K - K ^ 2 * (1 / R)) - K * polyMvP ≤ S) :
    c * placeMaxMembership + mu + polyMvP + c * e ≤ S := by
  subst hc he
  have hK0 : 0 < K := by linarith
  have subgroupAux_124 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have hR0Aux : 0 < R := by linarith
  have hv0Aux : 0 ≤ 1 / R := one_div_nonneg.mpr hR0Aux.le
  have hu1 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK
  have hKu : K * (1 / K) = 1 := mul_one_div_cancel hK0.ne'
  have h12 : 12 * K ^ 2 * (1 / (12 * K ^ 2)) = 1 :=
    mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 2)).ne'
  have hF : 100 * K ^ 3 * (1 / R) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hR hv0Aux
    have hValueEqZero_16 : R * (1 / R) = 1 := mul_one_div_cancel hR0Aux.ne'
    linarith
  have hExpEqExpLeExp_2 : 0 ≤ K * w := mul_nonneg hK0.le hw
  have hPowEqMulNonneg_3 : 0 ≤ K ^ 3 * w := mul_nonneg (pow_nonneg hK0.le 3) hw
  have hcoordEach := mul_le_mul_of_nonneg_left hF hExpEqExpLeExp_2
  have NumLam := mul_le_mul_of_nonneg_left hF hPowEqMulNonneg_3
  have E1Impl : K ^ 4 * w * (1 / K) = K ^ 3 * w := by linear_combination (K ^ 3 * w) * hKu
  have E2 : K ^ 4 * w * (1 / (12 * K ^ 2)) = K ^ 2 * w / 12 := by
    linear_combination (K ^ 2 * w / 12) * h12
  have colEqMemValSubring : c1 * (1 / K) ≤ c1 := mul_le_of_le_one_right hC1Nonneg hu1
  have BinaryPolynomial : polyMvP * (1 / K) ≤ polyMvP := mul_le_of_le_one_right hValueNonneg_62 hu1
  have MumfordTateBounds : 0 ≤ c1 * (K ^ 2 * (1 / R)) := mul_nonneg hC1Nonneg (mul_nonneg (by positivity) hv0Aux)
  have ModelSpecCond : 0 ≤ polyMvP * (K ^ 2 * (1 / R)) := mul_nonneg hValueNonneg_62 (mul_nonneg (by positivity) hv0Aux)
  have ModelSpecCond_2 : c1 * ga ≤ w * (K ^ 2 / 4) := mul_le_mul hc1 hga hGaNonneg hw
  have AlgNumbersSubgroupCond : polyMvP * ga ≤ w / 20 * (K ^ 2 / 4) := mul_le_mul intermediateFieldAdjoin_53 hga hGaNonneg (by linarith)
  have logLeFinrank_2 : K * polyMvP ≤ K * (w / 20) := mul_le_mul_of_nonneg_left intermediateFieldAdjoin_53 hK0.le
  have NumFieldAlgNumbersCond_3 : polyMvP ≤ K * polyMvP := le_mul_of_one_le_left hValueNonneg_62 hK
  have hMulEqMulLeMulOfNonnegLeft : 12 * K ^ 4 * w * placeMaxMembership ≤ 12 * K ^ 4 * w * (ga + 2 * (1 / (12 * K ^ 2)) + 1 / R) :=
    mul_le_mul_of_nonneg_left hAddBound_25 (mul_nonneg (by positivity) hw)
  have M0 : K ≤ K ^ 2 := by nlinarith
  have M1Impl : K ^ 2 ≤ K ^ 3 := by nlinarith
  have M2 : K ^ 2 * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right M1Impl hw
  have M3Impl : K * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right (M0.trans M1Impl) hw
  have FrobeniusCongruences : w ≤ K ^ 3 * w := le_mul_of_one_le_left hw subgroupAux_124
  linarith

/-- 以 c * K ^ 2 / 3 为上界。 -/
theorem maxLePow_3 {φ : Type} [Fintype φ] (A : Finset φ) (K c b θ : ℝ) (G : φ → ℕ) (d : φ → ℝ)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hb : b ≤ c) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K) :
    ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ c * K ^ 2 / 3 := by
  have hKc : 0 ≤ K * c := mul_nonneg hK hc
  have htermA : ∀ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ 1 / 4 * (K * c) := by
    intro f
    have hG0Aux : (0 : ℝ) ≤ G f := Nat.cast_nonneg _
    have hm : max 0 ((G f : ℝ) * b - 4 * θ) ≤ K * c := by
      apply max_le hKc
      have : (G f : ℝ) * b ≤ (G f : ℝ) * c := mul_le_mul_of_nonneg_left hb hG0Aux
      have : (G f : ℝ) * c ≤ K * c := mul_le_mul_of_nonneg_right (hG f) hc
      linarith
    exact mul_le_mul (hd f).2 hm (le_max_left _ _) (by norm_num)
  have hMulNonnegEq_6 := mul_nonneg hK hKc
  calc ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ ∑ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun f _ _ => mul_nonneg (hd f).1 (le_max_left _ _))
    _ ≤ ∑ _f : φ, 1 / 4 * (K * c) := Finset.sum_le_sum (fun f _ => htermA f)
    _ = (Fintype.card φ : ℝ) * (1 / 4 * (K * c)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ K * (1 / 4 * (K * c)) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ c * K ^ 2 / 3 := by linarith

/-- 给出 a * (γ + 1 / K - K ^ 2 * (1 / R)) - K * θ 的上界。 -/
theorem powLeMax_5 {φ : Type} [Fintype φ] (A : Finset φ) (K R a θ γ : ℝ) (G : φ → ℕ) (d : φ → ℝ)
    (hK : 0 ≤ K) (hR0Aux : 0 < R) (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K)
    (hA : ∀ f, f ∉ A → G f = 0 ∨ d f < 1 / R)
    (hsum : γ + 1 / K ≤ ∑ f, (G f : ℝ) * d f) :
    a * (γ + 1 / K - K ^ 2 * (1 / R)) - K * θ ≤ ∑ f ∈ A, d f * max 0 ((G f : ℝ) * a - 4 * θ) := by
  classical
  have hMulDistinct_2 : 0 ≤ K * (1 / R) := mul_nonneg hK (one_div_nonneg.mpr hR0Aux.le)
  have hdA : ∑ f ∈ A, d f ≤ K / 4 := by
    calc ∑ f ∈ A, d f ≤ ∑ f, d f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun f _ _ => (hd f).1)
      _ ≤ ∑ _f : φ, (1 / 4 : ℝ) := Finset.sum_le_sum (fun f _ => (hd f).2)
      _ = (Fintype.card φ : ℝ) * (1 / 4) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K / 4 := by linarith
  have hex : ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K ^ 2 * (1 / R) := by
    have htermA : ∀ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K * (1 / R) := by
      intro f hf
      rw [Finset.mem_compl] at hf
      rcases hA f hf with h | h
      · rw [h, Nat.cast_zero, zero_mul]; exact hMulDistinct_2
      · exact mul_le_mul (hG f) h.le (hd f).1 hK
    calc ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ ∑ _f ∈ Aᶜ, K * (1 / R) := Finset.sum_le_sum htermA
      _ ≤ ∑ _f : φ, K * (1 / R) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hMulDistinct_2)
      _ = (Fintype.card φ : ℝ) * (K * (1 / R)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K * (K * (1 / R)) := mul_le_mul_of_nonneg_right hcard hMulDistinct_2
      _ = K ^ 2 * (1 / R) := by ring
  have hsplit : ∑ f ∈ A, (G f : ℝ) * d f + ∑ f ∈ Aᶜ, (G f : ℝ) * d f = ∑ f, (G f : ℝ) * d f :=
    Finset.sum_add_sum_compl A _
  have hinAux : γ + 1 / K - K ^ 2 * (1 / R) ≤ ∑ f ∈ A, (G f : ℝ) * d f := by linarith
  have hlowAux : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) ≤ ∑ f ∈ A,
      d f * max 0 ((G f : ℝ) * a - 4 * θ) :=
    Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hd f).1)
  have hexpAux : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) =
      a * ∑ f ∈ A, (G f : ℝ) * d f - 4 * θ * ∑ f ∈ A, d f := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun f _ => by ring)
  have h1 : a * (γ + 1 / K - K ^ 2 * (1 / R)) ≤ a * ∑ f ∈ A, (G f : ℝ) * d f :=
    mul_le_mul_of_nonneg_left hinAux ha
  have h2 : 4 * θ * ∑ f ∈ A, d f ≤ 4 * θ * (K / 4) := mul_le_mul_of_nonneg_left hdA (by linarith)
  linarith

set_option maxHeartbeats 450000 in
/-- 分情况证明条件 CardCond_14。 -/
theorem oneLePow_2 : CardCond_14 := by
  intro ι φ _ _ s k _hι hφ hk _hs g τ γ natIdealEq_2 hτ hj
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have subgroupAux_124 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hK
  have hK2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hR : 100 * (k : ℝ) ^ 3 ≤ (CardAbs.sz k : ℝ) := by exact_mod_cast powBoundAux_257 k
  have hR0Aux : (0 : ℝ) < CardAbs.sz k := by linarith
  have hRangeMembership : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
  have heC : eCImpl k = 1 / (12 * (k : ℝ) ^ 2) := rfl
  have he0 : 0 ≤ eCImpl k := by rw [heC]; positivity
  have hOneDivEq : eCImpl k ≤ 1 / 12 := by
    rw [heC]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have mvPolyOptionEquivPoly : eCImpl k / k ≤ 1 / 12 := le_trans (div_le_self he0 hK) hOneDivEq
  have hMulEqMulNonneg_9 : 0 ≤ eCImpl k / k := div_nonneg he0 hK0.le
  have hZModEq_12 : ∀ j, j < s → ∑ f, (g j f : ℝ) * natIdealEq_2 j f ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h := hj j hj'
    calc ∑ f, (g j f : ℝ) * natIdealEq_2 j f ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
          Finset.sum_le_sum (fun f _ => mul_le_mul (by exact_mod_cast (h.1 f).1) (h.1 f).2.2
            (h.1 f).2.1 hK0.le)
      _ = (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) := mul_le_mul_of_nonneg_right hRangeMembership (by positivity)
      _ = (k : ℝ) ^ 2 / 4 := by ring
  have hCardEq_22 : ∀ j, j < s → γ j ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h1 := (hj j hj').2.2
    have h2 := hZModEq_12 j hj'
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have cardLeOfAddLeRight : ∀ l, ⌈(τ l + eCImpl k / k) * (CardAbs.sz k : ℝ)⌉₊ < CardAbs.sz k := by
    intro l
    have hy0 : 0 ≤ (τ l + eCImpl k / k) * (CardAbs.sz k : ℝ) := mul_nonneg (by linarith [(hτ l).1]) hR0Aux.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (τ l + eCImpl k / k) * (CardAbs.sz k : ℝ) ≤ (1 / 4 + 1 / 12) * (CardAbs.sz k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [(hτ l).2]) hR0Aux.le
    have h3 : (⌈(τ l + eCImpl k / k) * (CardAbs.sz k : ℝ)⌉₊ : ℝ) < CardAbs.sz k := by linarith
    exact_mod_cast h3
  have hgq : ∀ i : Fin s, ⌈(γ i + 2 * eCImpl k) * (CardAbs.sz k : ℝ)⌉₊ ≤ k * k * CardAbs.sz k := by
    intro i
    have hIsLtEq := hCardEq_22 i i.isLt
    have hValueNonneg_24 := (hj i i.isLt).2.1
    have hy0 : 0 ≤ (γ i + 2 * eCImpl k) * (CardAbs.sz k : ℝ) := mul_nonneg (by linarith) hR0Aux.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (γ i + 2 * eCImpl k) * (CardAbs.sz k : ℝ) ≤ ((k : ℝ) ^ 2 / 4 + 1 / 6) * (CardAbs.sz k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hR0Aux.le
    have h4 : (CardAbs.sz k : ℝ) ≤ (k : ℝ) ^ 2 * (CardAbs.sz k : ℝ) := le_mul_of_one_le_left hR0Aux.le hK2
    have h3 : (⌈(γ i + 2 * eCImpl k) * (CardAbs.sz k : ℝ)⌉₊ : ℝ) ≤ ((k * k * CardAbs.sz k : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast h3
  refine ⟨(fun l => ⟨⌈(τ l + eCImpl k / k) * (CardAbs.sz k : ℝ)⌉₊, cardLeOfAddLeRight l⟩,
      fun i => ⟨⌈(γ i + 2 * eCImpl k) * (CardAbs.sz k : ℝ)⌉₊, Nat.lt_succ_of_le (hgq i)⟩,
      fun i f => ⟨g i f, Nat.lt_succ_of_le ((hj i i.isLt).1 f).1⟩,
      fun i f => decide (1 ≤ g i f ∧ 1 / (CardAbs.sz k : ℝ) ≤ natIdealEq_2 i f)), ?_, ?_, ?_⟩

  · unfold MaxSubgroupCond
    refine ⟨?_, ?_, ?_⟩
    · intro i f h
      dsimp only at h ⊢
      simp only [decide_eq_true_eq] at h
      exact ⟨rfl, h.1⟩
    · intro l
      have hy0 : 0 ≤ (τ l + eCImpl k / k) * (CardAbs.sz k : ℝ) :=
          mul_nonneg (by linarith [(hτ l).1]) hR0Aux.le
      have h1 := Nat.ceil_lt_add_one hy0
      have h0 := Nat.le_ceil ((τ l + eCImpl k / k) * (CardAbs.sz k : ℝ))
      have h3 : (τ l + eCImpl k / k + 3 / (CardAbs.sz k : ℝ)) * (CardAbs.sz k : ℝ) =
          (τ l + eCImpl k / k) * (CardAbs.sz k : ℝ) + 3 := by
        rw [add_mul, div_mul_cancel₀ (3 : ℝ) hR0Aux.ne']
      unfold maxSubgroup
      dsimp only
      push_cast
      constructor
      · rw [le_div_iff₀ hR0Aux]
        exact le_trans h0 (le_max_right _ _)
      · rw [div_le_iff₀ hR0Aux, h3]
        apply max_le <;> linarith
    · intro i
      unfold subEvalEq
      dsimp only
      rw [le_div_iff₀ hR0Aux]
      exact Nat.le_ceil _
  · unfold HeightGap
    refine ⟨?_, ?_, ?_⟩
    · intro i f _
      exact ((hj i i.isLt).1 f).2.1
    · intro i
      unfold intermediateFieldAux_14 maxIntermediateField maxAux_7 subEvalEq
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, hValueNonneg_36, hByEq_20, hValuePos_26, hEmbeddingEqNormEmbeddingLeHouse⟩ := powPos_5 k s (↑i + 1) hk (by omega) (by omega)
      have h12 : 12 * (k : ℝ) ^ 4 * (1 / (12 * (k : ℝ) ^ 4)) = 1 :=
        mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 4)).ne'
      have hw : 0 ≤ mvPolyBound k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) :=
        mul_nonneg hcpos.le (one_div_nonneg.mpr (by positivity))
      have hwc : mvPolyBound k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) ≤ mvPolyBound k s (↑i + 1) * (1 / 12) := by
        apply mul_le_mul_of_nonneg_left _ hcpos.le
        apply one_div_le_one_div_of_le (by norm_num)
        have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
        linarith
      have hmuImpl : intermediateFieldIoc k s (↑i + 1) ≤ (1 + 2 * (k : ℝ)) * intermediateFieldAux_2 k s := by
        unfold intermediateFieldIoc
        have : ((s - (↑i + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - (↑i + 1) ≤ k)
        exact mul_le_mul_of_nonneg_right (by linarith) hValuePos_26
      have hAddBound_25 : (⌈(γ ↑i + 2 * eCImpl k) * (CardAbs.sz k : ℝ)⌉₊ : ℝ) / (CardAbs.sz k : ℝ) ≤
          γ ↑i + 2 * eCImpl k + 1 / (CardAbs.sz k : ℝ) := by
        have h5 : (γ ↑i + 2 * eCImpl k + 1 / (CardAbs.sz k : ℝ)) * (CardAbs.sz k : ℝ) =
            (γ ↑i + 2 * eCImpl k) * (CardAbs.sz k : ℝ) + 1 := by
          linear_combination one_div_mul_cancel hR0Aux.ne'
        rw [div_le_iff₀ hR0Aux, h5]
        exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith [hi.2.1]) hR0Aux.le)).le
      refine addLeS_2 (k : ℝ) (CardAbs.sz k : ℝ) (mvPolyBound k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4))) _ _
        (mvPolyBound k s (↑i + 1 - 1)) _ _ (γ ↑i) _ _ hK hR hw
        (by linear_combination (-mvPolyBound k s (↑i + 1)) * h12) heC hValueNonneg_36 hByEq_20 hValuePos_26 hEmbeddingEqNormEmbeddingLeHouse hmuImpl hi.2.1
        (hCardEq_22 i i.isLt) hAddBound_25 ?_
      refine powLeMax_5 _ (k : ℝ) (CardAbs.sz k : ℝ) _ (intermediateFieldAux_2 k s) (γ ↑i) (fun f => g ↑i f)
        (fun f => natIdealEq_2 ↑i f) hK0.le hR0Aux (by linarith) hValuePos_26 hRangeMembership (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩)
        (fun f => by exact_mod_cast (hi.1 f).1) (fun f hf => ?_) hi.2.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, not_and,
        not_le] at hf
      by_cases hg : g ↑i f = 0
      · exact Or.inl hg
      · exact Or.inr (hf (by omega))
    · intro i
      unfold maxIntermediateField maxAux_7
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, hValueNonneg_36, -, hValuePos_26, -⟩ := powPos_5 k s (↑i + 1) hk (by omega) (by omega)
      have hb : mvPolyBound k s (↑i + 1) - 2 * mvPolyBound k s (↑i + 1 - 1) - 4 * intermediateFieldAux_2 k s ≤ mvPolyBound k s (↑i + 1) := by
        linarith
      have lastBound := maxLePow_3 (Finset.univ.filter (fun f => decide (1 ≤ g i f ∧ 1 / (CardAbs.sz k : ℝ) ≤ natIdealEq_2 i f) = true))
        (k : ℝ) (mvPolyBound k s (↑i + 1))
        (mvPolyBound k s (↑i + 1) - 2 * mvPolyBound k s (↑i + 1 - 1) - 4 * intermediateFieldAux_2 k s)
        (intermediateFieldAux_2 k s) (fun f => g ↑i f)
        (fun f => natIdealEq_2 ↑i f) hK0.le hcpos.le hb hValuePos_26 hRangeMembership
        (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩) (fun f => Nat.cast_le.mpr (hi.1 f).1)
      exact lastBound
  · intro i f
    simp only [decide_eq_true_eq]

end Arithmetic.ConstTuple.RuleSystem

end

end
end

/- P.M39996 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits

open RMA
open IndepH (valEqZero7)
/-- 构造满足和式条件的 ν。 -/
theorem suppEqSum {A : AGG} {m : ℕ} (hm : 0 < m) (v : Fin m → ℕ)
    (n : Fin m → ∀ ℓ, A.X ℓ) (hn : ∀ k ℓ, (A.pl ℓ).intE (n k ℓ) = 0) :
    ∃ (ν : AGG.CharZeroInj A) (c : Nat.Primes → Fin m), (∀ ℓ ∈ ν.supp, ℓ ∈ valEqZero7 (v (c ℓ))) ∧
      (∀ ℓ, ν.n ℓ = n (c ℓ) ℓ) ∧ ((Pairwise fun k k' => Nat.Coprime (v k) (v k')) → ∀ f : ∀ ℓ, A.X ℓ → ℝ,
        ∑ ℓ ∈ ν.supp, f ℓ (ν.n ℓ) = ∑ k, ∑ ℓ ∈ valEqZero7 (v k), f ℓ (n k ℓ)) := by
  classical
  have block : ∀ ℓ : Nat.Primes, ∃ k, ∀ k', ℓ ∈ valEqZero7 (v k') → ℓ ∈ valEqZero7 (v k) := fun ℓ => by
    by_cases h : ∃ k, ℓ ∈ valEqZero7 (v k)
    exacts [h.imp fun _ hk _ _ => hk, ⟨⟨0, hm⟩, fun k hk => absurd ⟨k, hk⟩ h⟩]
  choose c hc using block
  refine ⟨⟨Finset.univ.biUnion fun k => valEqZero7 (v k), fun ℓ => n (c ℓ) ℓ, fun ℓ => hn _ ℓ⟩, c, fun ℓ hℓ => ?_,
    fun _ => rfl, fun isRelBind f => ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hℓ
    exact hc ℓ k hk
  · have disjointSpan : Pairwise fun k k' => Disjoint (valEqZero7 (v k)) (valEqZero7 (v k')) := fun k k' h =>
      Finset.disjoint_left.2 fun ℓ h₁ h₂ =>
        Finset.disjoint_left.1 (isRelBind h).disjoint_primeFactors (Finset.mem_subtype.1 h₁) (Finset.mem_subtype.1 h₂)
    rw [Finset.sum_biUnion fun k _ k' _ h => disjointSpan h]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ℓ hℓ => ?_
    have e : c ℓ = k := by_contra fun h => Finset.disjoint_left.1 (disjointSpan h) (hc ℓ k hℓ) hℓ
    rw [← e]
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R) {u : ℕ → ℕ}

theorem primeFactorsIff {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ valEqZero7 m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype

theorem logPos5 {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ valEqZero7 m) : 0 < Real.log ℓ / m.factorization ℓ := by
  obtain ⟨hp, hd, h0⟩ := Nat.mem_primeFactors.1 (primeFactorsIff.1 h)
  exact div_pos (Real.log_pos (by exact_mod_cast hp.one_lt)) (by exact_mod_cast hp.factorization_pos_of_dvd h0 hd)

theorem factorizationEqLog_2 (m : ℕ) : ∑ ℓ ∈ valEqZero7 m, (m.factorization ℓ : ℝ) * Real.log ℓ = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  exact Finset.sum_subtype_of_mem (fun p : ℕ => (m.factorization p : ℝ) * Real.log p)
    fun p hp => Nat.prime_of_mem_primeFactors hp

theorem valueNonneg_224 (n n' : S.MvPolyAevalCond) (i : ℕ) : 0 ≤ S.logFactor u n n' i :=
  div_nonneg (Finset.sum_nonneg fun _ h => mul_nonneg (logPos5 h).le (sq_nonneg _))
    (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))

theorem nBound_24 (n n' n'' : S.MvPolyAevalCond) (i : ℕ) : S.logFactor u n n'' i ≤ 2 * S.logFactor u n n' i + 2 * S.logFactor u n' n'' i := by
  simp only [logFactor, ← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ℓ h => ?_)
    (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have triA := pow_le_pow_left₀ dist_nonneg (dist_triangle (n i ℓ) (n' i ℓ) (n'' i ℓ)) 2
  have sq := triA.trans (add_sq_le (a := dist (n i ℓ) (n' i ℓ)) (b := dist (n' i ℓ) (n'' i ℓ)))
  linarith [mul_le_mul_of_nonneg_left sq (logPos5 h).le]

theorem distLeLog_15 (n n' : S.MvPolyAevalCond) {i : ℕ} (hu : 2 ≤ u i) (hl : 0 < (S.lam i : ℝ)) :
    (∑ ℓ ∈ valEqZero7 (u i), dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 ≤
      (Real.log (u i) * S.lam i) ^ 2 * S.logFactor u n n' i := by
  have log : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hu)
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (valEqZero7 (u i))
    (f := fun ℓ => ((u i).factorization ℓ : ℝ) * Real.log ℓ)
    (g := fun ℓ => Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2)
    (fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
    (fun ℓ h => mul_nonneg (logPos5 h).le (sq_nonneg _)) fun ℓ h => le_of_eq ?_).trans_eq ?_
  · have : ((u i).factorization ℓ : ℝ) ≠ 0 := fun e => by simpa [e] using logPos5 h
    field_simp
  · rw [factorizationEqLog_2, logFactor]
    field_simp

variable (hu : (valSr.fin u).SrLam R)
include hu

theorem tendstoGtLog :
    Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((valSr.fin u).depth R)) :=
  hu.2.1.filterGtLog.1

theorem finEq_5 : S.IntegralEqFilterCond u (fun _ _ => L2Pt.o) ∧ (S.surjIffVal (.fin u)).ν 0 = S.mvPEqEval u fun _ _ => L2Pt.o := by
  simpa only [RMA.valEqZero10, GeoPlace.intEq] using (S.finAux_3 hu).inlCond_2 0 _ repEqZero_2

/-- 选取 n 使 S.IntegralEqFilterCond u n。 -/
theorem existsLinkFin (Γ : ℕ → Subgroup sgEquiv) (p : (S.surjIffVal (.fin u)).B)
    (hp : ∀ h : ProjVarsAux, (∀ i, h i ∈ Γ i) → h • p = p) :
    ∃ n, S.IntegralEqFilterCond u n ∧ S.mvPEqEval u n = p ∧ ∀ i, ∀ ℓ ∈ valEqZero7 (u i), ∀ h ∈ Γ i, h • n i ℓ = n i ℓ := by
  have link := S.finAux_3 hu
  obtain ⟨n, valLePow, rfl⟩ := link.surj p
  have : ∀ i ℓ, IsIsometricSMul (Γ i) (S.A.X ℓ) := fun i ℓ => ⟨fun g => isometry_smul (S.A.X ℓ) g.1⟩
  have one := fun i => CAT0.distBound_87 (G := Γ i) (X := S.A.X) (valEqZero7 (u i)) (fun _ => logPos5)
    (fun ℓ => (S.A.pl ℓ).integralEqEq_5) (fun _ => L2Pt.o) (fun g ℓ => (S.A.intE3 ℓ g.1 L2Pt.o).2) (n i)
    fun g ℓ => ⟨S.A.B_pl_eq_univ ℓ ▸ Set.mem_univ _, (S.A.intE3 ℓ g.1 _).1.trans (valLePow.1 i ℓ)⟩
  choose n' h mem fix opTgt using one
  obtain ⟨existsCharZeroDet, submoduleGt_4⟩ := link.existsSmulInvSmulCastNeZero (fun i => h i) n valLePow
  have exMatFull := link.distEqPow _ _ existsCharZeroDet valLePow
  rw [← submoduleGt_4, hp _ fun i => (h i).2, dist_self, zero_pow two_ne_zero] at exMatFull
  have close : Tendsto (S.logFactor u n' n) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero (S.valueNonneg_224 _ _) (fun i => ?_) (by simpa using exMatFull.const_mul 2)
    rw [logFactor, logFactor, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (opTgt i) (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have sumGtNorm : S.IntegralEqFilterCond u n' := by
    obtain ⟨C, hC⟩ := valLePow.2
    refine ⟨fun i ℓ => (mem i ℓ).2, 2 * 1 + 2 * C, ?_⟩
    filter_upwards [hC, close.eventually_le_const one_pos] with i h₁ h₂
    linarith [S.nBound_24 (u := u) n' n (fun _ _ => L2Pt.o) i]
  refine ⟨n', sumGtNorm, ?_, fun i ℓ hℓ g hg => fix i ⟨g, hg⟩ ℓ hℓ⟩
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (tendsto_nhds_unique (link.distEqPow _ _ sumGtNorm valLePow) close))

theorem tendstoGtLog_11 {x : S.X} {y} {n : S.MvPolyAevalCond} (hy : S.InlH y x.1) (hn : S.IntegralEqFilterCond u n) :
    Tendsto (fun i => (∑ ℓ ∈ valEqZero7 (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((valSr.fin u).depth R * (S.surjIffVal (.fin u)).limTop x (S.mvPEqEval u n))) := by
  refine ((tendstoGtLog hu).mul ((S.finAux_3 hu).hTendstoGt x y n hy hn)).congr' ?_
  filter_upwards [hu.1] with i hi
  have log : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hi)
  field_simp

theorem distLeLam2 {n : S.MvPolyAevalCond} (hn : S.IntegralEqFilterCond u n) {a : ℝ}
    (ha : (valSr.fin u).depth R * dist (S.mvPEqEval u n) ((S.surjIffVal (.fin u)).ν 0) < a) : ∀ᶠ i in (R.U : Filter ℕ),
    ∑ ℓ ∈ valEqZero7 (u i), dist (n i ℓ) L2Pt.o * Real.log ℓ ≤ a * (S.lam i * R.J i) := by
  have h0 : 0 ≤ (valSr.fin u).depth R * dist (S.mvPEqEval u n) ((S.surjIffVal (.fin u)).ν 0) :=
    mul_nonneg hu.2.1.filterGtLog.2 dist_nonneg
  have lim := ((tendstoGtLog hu).pow 2).mul ((S.finAux_3 hu).distEqPow _ _ hn (S.finEq_5 hu).1)
  rw [← (S.finEq_5 hu).2, ← mul_pow] at lim
  filter_upwards [lim.eventually_le_const (pow_lt_pow_left₀ ha h0 two_ne_zero), hu.1, S.oneLeLam_3]
    with i hi h2 ⟨hl, hJA, _⟩
  have a0 : 0 ≤ a := h0.trans ha.le
  refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (Real.log_natCast_nonneg _))
    (by positivity) two_ne_zero).1 ((S.distLeLog_15 (u := u) n (fun _ _ => L2Pt.o) h2 (by positivity)).trans ?_)
  refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_right hi (sq_nonneg (S.lam i * R.J i))).trans_eq (by ring))
  field_simp

end IndepH
end APF.Ultralimits
end
end

/- P.M62512 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits

open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
private theorem valueNonneg_235 (τ : S.valLePow3.CharZeroInj) (hm : 0 < τ.m) : 0 ≤ τ.𝔞 :=
  (mul_nonneg (τ.ok ⟨0, hm⟩).2.1.filterGtLog.2 dist_nonneg).trans (τ.hValBd ⟨0, hm⟩)

private theorem boundNonneg (τ : S.valLePow3.CharZeroInj) : 0 ≤ τ.bound := by
  rcases τ.m.eq_zero_or_pos with hm | hm
  · simp [LimitGeometry.CharZeroInj.bound, hm]
  · exact mul_nonneg (by positivity) (S.valueNonneg_235 τ hm)

private theorem pairwiseEqValBound (τ : S.valLePow3.CharZeroInj) :
    ∃ (g : ProjVarsAux) (I : Fin τ.m → ℕ → Finset MAI) (n : Fin τ.m → S.MvPolyAevalCond),
      (∀ i, Pairwise fun k k' => Disjoint (I k i) (I k' i)) ∧ ∀ k, S.IntegralEqFilterCond (τ.u k) (n k) ∧
        S.mvPEqEval (τ.u k) (n k) = τ.pt k ∧ ∀ i, ∀ ℓ ∈ valEqZero7 (τ.u k i), ∀ h ∈ adjLeSm (coordPart (I k i)),
          (g i * h * (g i)⁻¹) • n k i ℓ = n k i ℓ := by
  obtain ⟨H, ⟨g, I, hI, hH⟩, fix⟩ := τ.fixed
  have one := fun k => S.existsLinkFin (τ.ok k)
    (fun i => (adjLeSm (coordPart (I k i))).comap (MulAut.conj (g i)).symm.toMonoidHom) (τ.pt k) fun h hh =>
      fix k h (hH k ▸ fun i ω m hm => congrFun (hh i ω) ⟨m, hm⟩)
  choose n valLePow e fixed using one
  refine ⟨g, I, n, hI, fun k => ⟨valLePow k, e k, fun i ℓ hℓ h hh => fixed k i ℓ hℓ _ ?_⟩⟩
  simpa [Subgroup.mem_comap, mul_assoc] using hh

/-- 逐步推得与极限有关的存在性结论。 -/
theorem filterLeBound (τ : S.valLePow3.CharZeroInj) : ∃ ν : ℕ → AGG.CharZeroInj S.A,
    (∀ i, ∀ ℓ ∈ (ν i).supp, ∃ k, (ℓ : ℕ) ∣ τ.u k i) ∧
    (∀ (x : S.X) y, S.InlH y x.1 → Tendsto (fun i => S.d.suppLog (ν i) (y i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.ht y - τ.mvP4 x))) ∧
    ∀ (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ) (c ε : ℝ), 0 < ε → (∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧
      BinFm.IntStep (y i) (ρ i) ∧ (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) ∧ RMA.radius (y i).negShift ≤ c * S.lam i) →
      ∀ᶠ i in (R.U : Filter ℕ), -S.d.suppLog (ν i) (y i) ≤ (τ.bound * c + ε) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  rcases τ.m.eq_zero_or_pos with hm | hm
  ·
    have : IsEmpty (Fin τ.m) := hm ▸ inferInstanceAs (IsEmpty (Fin 0))
    refine ⟨fun _ => .triv S.A, fun i ℓ h => absurd h (Finset.notMem_empty ℓ), fun x y hy => ?_,
      fun y ρ c ε hε hy => ?_⟩
    · simpa [ArakDeg.trivE, LimitGeometry.CharZeroInj.mvP4] using (IntLog.tendstoBound_3 hy.1).1
    · filter_upwards [hy, S.lamPos] with i hi pos
      simp only [ArakDeg.trivE, LimitGeometry.CharZeroInj.bound, hm]
      have := S.d.valNonneg4 hi.1
      have := mul_pos hε pos
      norm_num
      linarith
  obtain ⟨g, I, n, hI, hn⟩ := S.pairwiseEqValBound τ
  choose ν detCol mem pts sum using fun i =>
    suppEqSum hm (fun k => τ.u k i) (fun k => n k i) fun k => (hn k).1.1 i
  refine ⟨ν, fun i ℓ h => ⟨_, Nat.dvd_of_mem_primeFactors (primeFactorsIff.1 (mem i ℓ h))⟩, fun x y hy => ?_,
    fun y ρ c ε hε hy => ?_⟩
  · have isRelBind : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun k k' => Nat.Coprime (τ.u k i) (τ.u k' i) := by
      simp only [Pairwise, eventually_all]
      exact fun k k' h => τ.disjointSpan h
    have lim := (IntLog.tendstoBound_3 hy.1).1.sub
      (tendsto_finsetSum Finset.univ fun k _ => S.tendstoGtLog_11 (τ.ok k) hy (hn k).1)
    simp only [fun k => (hn k).2.1] at lim
    refine lim.congr' ?_
    filter_upwards [isRelBind] with i hi
    rw [ArakDeg.suppLog, sum i hi fun ℓ p => Real.log ℓ * (S.A.pl ℓ).b (y i) p, sub_div, Finset.sum_div]
  ·
    obtain ⟨a, close, ha⟩ : ∃ a, 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * a * c < τ.bound * c + ε / 2 ∧ τ.𝔞 < a := by
      have cont : ContinuousAt (fun a => 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * a * c) τ.𝔞 := by fun_prop
      exact (((cont.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi τ.𝔞))).exists
    have a0 : 0 ≤ a := (S.valueNonneg_235 τ hm).trans ha.le
    have size := eventually_all.2 fun k => S.distLeLam2 (τ.ok k) (hn k).1 (a := a)
      ((hn k).2.1 ▸ (τ.hValBd k).trans_lt ha)
    filter_upwards [hy, size, S.oneLeLam_3, S.logBound_146 (C := S.c₀ * (τ.m : ℝ) ^ (3 / 2 : ℝ)) (B := τ.m)
      (mul_nonneg S.hA.nonneg (by positivity)) (Nat.cast_nonneg _) a0 (half_pos hε)]
      with i ⟨fin, int, hρ, hc⟩ size ⟨hl, hJA, _⟩ err
    have ssAux := S.hA.clsA5 τ.m (fun k => I k i) (g i) (ν i) (detCol i) (a * (S.lam i * R.J i)) (hI i)
      (fun ℓ hℓ h hh => pts i ℓ ▸ (hn _).2.2 i ℓ (mem i ℓ hℓ) h hh) (fun k => le_trans ?_ (size k)) _ _ fin int
    · have main := mul_le_mul_of_nonneg_left hc
        (show 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (a * (S.lam i * R.J i)) by positivity)
      have := mul_le_mul_of_nonneg_right close.le (show 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i by positivity)
      linarith [err _ (Nat.cast_nonneg _) hρ]
    · rw [Finset.sum_congr rfl fun ℓ hℓ => by rw [pts i ℓ, (Finset.mem_filter.1 hℓ).2]]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ => ?_) fun ℓ _ _ =>
        mul_nonneg dist_nonneg (Real.log_natCast_nonneg _)
      exact (Finset.mem_filter.1 hℓ).2 ▸ mem i ℓ (Finset.mem_filter.1 hℓ).1

/-- 给出 -S.D x + τ.mvP4 x 的上界。 -/
theorem ssAux (τ : S.valLePow3.CharZeroInj) (x : S.X) : -S.D x + τ.mvP4 x ≤ τ.bound * idealEqLog x := by
  obtain ⟨ν, -, lim, bound⟩ := S.filterLeBound τ
  obtain ⟨y, hy, least⟩ := S.inlCondEq x
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨K, hK⟩ := hρ.bound
  have range : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) := by
    filter_upwards [hK, R.powBoundAux_359 K (s := 1 / 10) (t := 1 / 2) (by norm_num) one_pos, S.oneLeLam_3] with i h₁ h₂ h
    rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h.2.1) _)] at h₁
    linarith
  have le : ∀ ε > 0, -(S.ht y - τ.mvP4 x) ≤ τ.bound * (idealEqLog x + ε) + ε := fun ε hε => by
    have norm := S.lamBound_33 hy.tendstoGtLam.2.1 (lt_add_of_pos_right _ hε)
    refine le_of_tendsto (lim x y hy).neg ?_
    filter_upwards [bound y ρ (idealEqLog x + ε) ε hε ((range.and norm).mono fun i h => ⟨hy.1.fin i, int i, h⟩),
      S.lamPos] with i hi pos
    rwa [← neg_div, div_le_iff₀ pos]
  have cont : ContinuousAt (fun ε => τ.bound * (idealEqLog x + ε) + ε) 0 := by fun_prop
  have := ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds) 
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) le)
  rw [least] at this
  linarith

private theorem monoLeTrans {a c : ℕ → ℕ} (hc : R.FilterExp2 (coeffEqSupp c)) (h : ∀ i, a i ≤ c i) : R.FilterExp2 (coeffEqSupp a) := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨C, hC.mono fun i hi => le_trans ?_ hi⟩
  simpa using h i

/-- 清除分母后证明极限的比较关系。 -/
theorem mvPolyLeValSubring {a b c : ℕ → ℕ} (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i))
    (hc : R.FilterExp2 (coeffEqSupp c)) : ∀ (τ : S.valLePow3.CharZeroInj) (A₀ A₁ : ℝ≥0) (z₀ z₁ existsEqNegOfNatSmul y : S.X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ S.isBddGtFm A₀ → z₁ ∈ S.isBddGtFm A₀ → existsEqNegOfNatSmul ∈ S.isBddGtFm A₀ → y ∈ S.isBddGtFm A₁ →
    -S.D y + τ.mvP4 y + S.tendstoGtMvPoly a y z₀ + S.tendstoGtMvPoly b y z₁ + S.tendstoGtMvPoly c y existsEqNegOfNatSmul + S.infLog a c y z₀ ≤
      (valSr.fin c).depth R * (idealEqLog y * (S.SSImpl z₀ z₁ existsEqNegOfNatSmul + idealEqLog y) + 9 * A₁ ^ 2) +
      ((S.D z₀ - τ.mvP4 z₀) + (S.D z₁ - τ.mvP4 z₁) + (S.D existsEqNegOfNatSmul - τ.mvP4 existsEqNegOfNatSmul)) + 2 * (3 * A₀ + A₁) * τ.bound := by
  intro τ A₀ A₁ z₀ z₁ existsEqNegOfNatSmul y isRelBind b₀ b₁ bi hEdivLtOfLtMulEq
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  have hbc : ∀ i, b i ≤ c i := fun i => (h i).2.2.1 ▸ Nat.le_add_left _ _
  obtain ⟨ν, supp, lim, bound⟩ := S.filterLeBound τ
  obtain ⟨x₀, r₀, e₀, i₀⟩ := S.inlCondEqSupportMonom b₀
  obtain ⟨x₁, r₁, e₁, i₁⟩ := S.inlCondEqSupportMonom b₁
  obtain ⟨xiA, relIndexNeZero, condInr, ii⟩ := S.inlCondEqSupportMonom bi
  obtain ⟨w, rw, vAddRingChar, smAux59⟩ := S.inlCondEqSupportMonom hEdivLtOfLtMulEq
  set ρ₀ : ℕ → ℕ := fun i => max 1 ⌈(A₀ : ℝ) * S.lam i⌉₊
  set ρ₁ : ℕ → ℕ := fun i => max 1 ⌈(A₁ : ℝ) * S.lam i⌉₊
  have l₀ : Tendsto (fun i => (ρ₀ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 A₀) := S.tendstoGtMax_2 A₀
  have l₁ : Tendsto (fun i => (ρ₁ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 A₁) := S.tendstoGtMax_2 A₁
  have int : ∀ i v, BinFm.IntStep (![x₀ i, x₁ i, xiA i, w i] v) (![ρ₀ i, ρ₀ i, ρ₀ i, ρ₁ i] v) := fun i v => by
    fin_cases v
    exacts [(i₀ i).mono (le_max_right _ _), (i₁ i).mono (le_max_right _ _), (ii i).mono (le_max_right _ _),
      (smAux59 i).mono (le_max_right _ _)]
  have fin : ∀ i v, S.A.IsFinGenerated (![x₀ i, x₁ i, xiA i, w i] v) := fun i v => by
    fin_cases v
    exacts [r₀.1.fin i, r₁.1.fin i, relIndexNeZero.1.fin i, rw.1.fin i]
  choose h' powLeAck isIntIff hFinIdx3 elimBd4 using fun i =>
    supportMonomLeSupp S.hA.cls4 (h i) (le_max_left _ _) (le_max_left _ _) (fin i) (int i) (ν i)
  have off : ∀ᶠ i in (R.U : Filter ℕ), ∀ ℓ ∈ (ν i).supp, ¬ (ℓ : ℕ) ∣ a i * b i * c i * (a i + c i) := by
    filter_upwards [eventually_all.2 isRelBind] with i hi ℓ hℓ hd
    obtain ⟨k, hk⟩ := supp i ℓ hℓ
    exact ℓ.2.ne_one (Nat.eq_one_of_dvd_coprimes (hi k) hk hd)
  have real := S.tendstoGtLam_15 hac hc (ρ := ρ₁) (ρ' := ρ₀) (e := A₀ + A₁ + 1) rw r₀ (by
    filter_upwards [S.lamBound_33 l₁ (c' := A₀ + A₁ + 1) (by linarith [A₀.coe_nonneg]),
      S.lamBound_33 l₀ (c' := A₀ + A₁ + 1) (by linarith [A₁.coe_nonneg])] with i h₁ h₀
    exact ⟨int i 3, int i 0, h₁, h₀⟩)
  have left := ((((lim y w rw).neg.add (S.tendstoGtMvPoly_2 (monoLeTrans hc fun i => (hac i).2) rw r₀)).add
    (S.tendstoGtMvPoly_2 (monoLeTrans hc hbc) rw r₁)).add (S.tendstoGtMvPoly_2 hc rw relIndexNeZero)).add real
  have right := (hc.filterGtLog.1.mul ((rw.tendstoGtLam.2.1.mul ((S.tendstoGtTri r₀ r₁ relIndexNeZero).add rw.tendstoGtLam.1)).add
    ((l₁.pow 2).const_mul 9))).add (((lim z₀ x₀ r₀).add (lim z₁ x₁ r₁)).add (lim existsEqNegOfNatSmul xiA relIndexNeZero))
  rw [e₀, e₁, condInr] at right
  rw [vAddRingChar] at left
  have total : Tendsto (fun i => ((3 * ρ₀ i + ρ₁ i : ℕ) : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 (3 * A₀ + A₁)) :=
    ((l₀.const_mul 3).add l₁).congr fun i => by push_cast; ring
  have le := fun ε (hε : 0 < ε) => le_of_tendsto (b := τ.bound * (3 * A₀ + A₁ + ε) + ε + ε) (left.sub right) (by
    have range := S.lamBound_33 total (lt_add_of_pos_right _ hε)
    have ssAux := bound h' (fun i => 3 * ρ₀ i + ρ₁ i) (3 * A₀ + A₁ + ε) ε hε (by
      filter_upwards [range, S.oneLeLam_3,
        R.powBoundAux_359 (3 * A₀ + A₁ + ε) (s := 1 / 20) (t := 1 / 2) (by norm_num) one_pos] with i hi ⟨_, _, hl⟩ hJA
      have := mul_le_mul_of_nonneg_left hl (show 0 ≤ 3 * (A₀ : ℝ) + A₁ + ε by positivity)
      exact ⟨powLeAck i, isIntIff i, by linarith, (hFinIdx3 i).trans hi⟩)
    filter_upwards [ssAux, off, range, S.rLeLam_2 (e := 3 * A₀ + A₁ + ε) S.hA.nonneg hε, S.oneLeLam_3]
      with i ssAux off range err ⟨hl, hJA, _⟩
    have := elimBd4 i off
    have := err _ (Nat.cast_nonneg _) range
    rw [← mul_le_mul_iff_left₀ (show 0 < (S.lam i : ℝ) ^ 2 * R.J i by positivity)]
    simp only [triA]
    field_simp
    linarith)
  have cont : ContinuousAt (fun ε => τ.bound * (3 * A₀ + A₁ + ε) + ε + ε) 0 := by fun_prop
  have := ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) le)
  have := mul_nonneg (S.boundNonneg τ) (show 0 ≤ 3 * (A₀ : ℝ) + A₁ by positivity)
  change _ ≤ R.logLeRk2 (fun i => Real.log (c i)) * (RMA.radius y.1 * (_ + RMA.radius y.1) + _) + _ + _
  linarith

end IndepH

end APF.Ultralimits
end
end

/- P.M39891 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS

theorem realVolume (P : BindD) {B : Type} [Fintype B] (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
    (hε' : 100 * (Fintype.card B + 1) * P.ε ≤ 1) (hA : 0 ≤ P.A) (hΔ : 0 ≤ P.Δ) (hAN : P.A * P.N = P.ε * κ)
    (hN : P.N ^ 2 ≤ P.ε ^ 2 * κ) (hr : P.r = (IntgGeLe.charpolyE j κ fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B)
    {G : Set (B → ℝ)} (hG : ∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) {S : Set (srA B)} (hS : MeasurableSet S)
    (hvol : volume S = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G)
    (prodMulDistribHprod : ∀ ω ∈ S, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) :
    |(exCastSubmat j κ).real S - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G) := by
  have hFiniteRangeEq : volume G ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_Icc (a := 0) (b := fun _ => 4 * P.N)).measure_ne_top
      (measure_mono fun x hx => ⟨fun β => (hG x hx β).1, fun β => (hG x hx β).2⟩)
  have hfin : volume S ≠ ⊤ := hvol ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFiniteRangeEq
  have hRealEqTrue : volume.real S = P.Δ ^ Fintype.card B * volume.real G := by
    rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hΔ _), Measure.real]
  have h := IntgGeLe.depLeCard j hκ hS hfin fun ω hω => IntgGeLe.charpolyEqCard j hκ hε hε' hA hAN hN (prodMulDistribHprod ω hω)
  rw [hRealEqTrue] at h
  simpa only [hr, mul_assoc] using h

theorem charpolyEqEq_2 {B : Type} [Fintype B] (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (IntgGeLe.charpolyE j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B * σ ^ Fintype.card B =
      (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [IntgGeLe.charpolyE, IntgGeLe.powEq_89 _ hσ, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, mul_pow]
  field_simp
  ring

/-- 清除分母后证明 1 ≤ maxSqrt b n ε 等条件。 -/
theorem oneLeMaxSqrt (b n : ℕ) {ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    1 ≤ maxSqrt b n ε ∧ 20 * (n : ℝ) ≤ maxSqrt b n ε ∧
      Real.exp (-(maxSqrt b n ε / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have hn0Aux : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set X : ℝ := (b + 2) * Real.log (1 / ε) + b * Real.log 3 with hX
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have realAux_36 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hClBallMem : 0 ≤ X := by positivity
  set M : ℝ := max 5 (Real.sqrt X) with hM
  have hA : maxSqrt b n ε = 4 * n * M := rfl
  have hq : maxSqrt b n ε / (4 * n) = M := by
    rw [hA]; exact mul_div_cancel_left₀ M (by positivity)
  have varsX_3 : 5 ≤ M := le_max_left _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; nlinarith
  · rw [hq]
    have extAux_17 : X ≤ M ^ 2 := by
      have h1 : Real.sqrt X ≤ M := le_max_right _ _
      have h2 := Real.sq_sqrt hClBallMem
      nlinarith [Real.sqrt_nonneg X]
    have hexpAux : Real.exp (-M ^ 2) ≤ Real.exp (-X) := Real.exp_le_exp.2 (by linarith)
    have hvalAux : Real.exp (-X) * 3 ^ b = ε ^ 2 * ε ^ b := by
      have e1 : -X = ((b + 2 : ℕ) : ℝ) * Real.log ε + -((b : ℝ) * Real.log 3) := by
        rw [hX, one_div, Real.log_inv]; push_cast; ring
      rw [e1, Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hε, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      have h3 : (3 : ℝ) ^ b ≠ 0 := by positivity
      field_simp
      ring
    calc Real.exp (-M ^ 2) * 3 ^ b ≤ Real.exp (-X) * 3 ^ b := by gcongr
      _ = ε ^ 2 * ε ^ b := hvalAux

/-- 利用单调性证明特征多项式的比较关系。 -/
theorem expLeCharpolyEq {B : Type} [Fintype B] (j : B → ℕ) (n : ℕ) (A : ℝ) (hjn : ∀ β, j β + 1 ≤ n) :
    (Real.exp (-A ^ 2 / 2) / (2 * Real.pi * n)) ^ Fintype.card B ≤ IntgGeLe.charpolyE j 1 fun _ => (A, 0) := by
  unfold IntgGeLe.charpolyE
  rw [← Finset.card_univ, ← Finset.prod_const]
  gcongr with β hβ
  rw [IntgGeLe.expEq_67 _ one_pos]
  have hj : (1 : ℝ) ≤ (j β : ℝ) + 1 := by
    have := (Nat.cast_nonneg (j β) : (0 : ℝ) ≤ _); linarith
  have hJBd2 : (j β : ℝ) + 1 ≤ n := by exact_mod_cast hjn β
  have e : (A, (0 : ℝ)).1 ^ 2 + (A, (0 : ℝ)).2 ^ 2 = A ^ 2 := by simp
  rw [e, mul_one]
  have h1 : (2 * Real.pi * (n : ℝ))⁻¹ ≤ (2 * Real.pi * ((j β : ℝ) + 1))⁻¹ := by
    apply inv_anti₀ (by positivity)
    gcongr
  have h2 : Real.exp (-A ^ 2 / 2) ≤ Real.exp (-A ^ 2 / (2 * ((j β : ℝ) + 1))) := by
    apply Real.exp_le_exp.2
    have h3 : A ^ 2 / (2 * ((j β : ℝ) + 1)) ≤ A ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg A) (by norm_num) (by linarith)
    rw [neg_div, neg_div]
    linarith
  rw [div_eq_mul_inv, mul_comm (2 * Real.pi * ((j β : ℝ) + 1))⁻¹]
  exact mul_le_mul h2 h1 (by positivity) (by positivity)

/-- 选取 P 使 P.A = A * σ。 -/
theorem charpolyEqEq_3 {B : Type} [Fintype B] (j : B → ℕ) {ε n A ρ : ℝ} (hε : 0 < ε)
    (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) (hn : 0 < n) (hjn : ∀ β, (j β : ℝ) + 1 ≤ n)
    (hA₁ : 1 ≤ A) (hAn : 20 * n ≤ A)
    (finsuppSingle_53 : Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ Fintype.card B ≤ ε ^ 2 * ε ^ Fintype.card B)
    (hρ : 0 < ρ) (htailAux_3 : 5 * (ε / A) ≤ ρ)
    (htail : (∑ β, ((j β : ℝ) + 1)) / ρ ^ 2 ≤
      ε ^ 2 * ((IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * (ε * (ε / A)) ^ Fintype.card B * (ε * (ε / A)) ^ Fintype.card B)) :
    ∀ σ, max 3 (8 / (ε * (ε * (ε / A)))) ≤ σ → ∃ P : BindD, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧
      P.ε = ε ∧ P.SrLam j (σ ^ 2) ∧
      (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * (ε * (ε / A)) ^ Fintype.card B * ((ε / A) / Fintype.card B) ^ Fintype.card B
        ≤ P.r * volume.real (coeffCond B P.N) := by
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  have hA : 0 < A := one_pos.trans_le hA₁
  set ν := ε / A with hν
  have hDivPos3 : 0 < ν := by positivity
  have hDivLeSelfEq_2 : ν ≤ ε := div_le_self hε.le hA₁
  have hMulEqMulDivCancel : A * ν = ε := by rw [hν]; field_simp
  set c := (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hc₀ : 0 < c := mul_pos (Finset.prod_pos fun β _ => IntgGeLe.valuePos_56 _ one_pos _) (by positivity)
  intro σ hValGt
  have hLeMaxLeftEq_16 : 3 ≤ σ := (le_max_left _ _).trans hValGt
  have hσ : 0 < σ := by linarith
  have hbig : 8 ≤ σ * (ε * (ε * ν)) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hValGt)
  let P : BindD :=
    { A := A * σ, N := ν * σ, Δ := ε * (ν * σ), R := ρ * σ, ε := ε, s := A * σ / (2 * n)
      r := (IntgGeLe.charpolyE j (σ ^ 2) fun _ => (A * σ, 0)) * (ε * (ν * σ)) ^ b }
  have hr : P.r * σ ^ b = c := by simpa only [P, hc, hb, mul_assoc] using charpolyEqEq_2 j A (ε * ν) hσ
  have hr₀ : 0 < P.r := (mul_pos_iff_of_pos_right (pow_pos hσ b)).1 (hr ▸ hc₀)
  have hN : 0 < P.N := mul_pos hDivPos3 hσ
  have hΔ : 0 < P.Δ := mul_pos hε hN
  have hNBound_11 : P.Δ ≤ P.N := mul_le_of_le_one_left hN.le hε₁
  have hflatA := @realVolume P B _ j (σ ^ 2) (by positivity) hε hε' (mul_pos hA hσ).le hΔ.le
    (show A * σ * (ν * σ) = ε * σ ^ 2 by rw [← hMulEqMulDivCancel]; ring)
    (show (ν * σ) ^ 2 ≤ ε ^ 2 * σ ^ 2 by rw [mul_pow]; gcongr) rfl
  refine ⟨P, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine
      { ε_pos := hε, cardDepLe := hε', variableChangeEq := rfl, cartanMatrixPosDef := mul_pos hA hσ
        facBd := show 8 ≤ ε * (ε * (ν * σ)) by linarith
        hMulBound_2 := show 5 * (ν * σ) ≤ ρ * σ by nlinarith
        r_pos := hr₀
        hMulBound_9 := fun G hG hG' => hflatA hG' (P.measurableSetSubring_6 hG) (P.volumeEqENNReal_2 hΔ.le hG) ?_
        hMulBound_18 := fun G hG hG' => hflatA hG' (P.measurableSetSubring_5 hG) (P.volumeEqENNReal_5 hΔ.le hG) ?_
        tail := ?_
        hValueNonneg_16 := show 0 ≤ A * σ / (2 * n) by positivity
        completionE := fun β => ?_
        small := ?_ }
    · rintro ω ⟨hvAux, hx⟩ β
      have h₁ := hvAux β
      have h₂ := hG' _ hx β
      simp only [morGt, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · rintro ω ⟨hvAux, hx⟩ β
      have h₁ := hvAux β
      have h₂ := hG' _ hx β
      simp only [morGt, BindD.y, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · refine (IntgGeLe.realLeSum j (by positivity) (mul_pos hρ hσ)).trans ?_
      have h₁ : P.r * P.Δ ^ b = c * (ε * ν) ^ b := by
        rw [← hr]
        simp only [P, mul_pow]
        ring
      rw [h₁, mul_pow, mul_div_mul_right _ _ (by positivity)]
      exact htail
    ·
      have hq : 5 * σ ≤ A * σ / (4 * n) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h₁ : A * σ / n ≤ (P.A + P.Δ) / (j β + 1) :=
        div_le_div₀ (add_pos (mul_pos hA hσ) hΔ).le (le_add_of_nonneg_right hΔ.le) (by positivity) (hjn β)
      have h₂ : P.N ≤ σ := mul_le_of_le_one_left hσ.le (hDivLeSelfEq_2.trans hε₁)
      have h₃ : A * σ / n = 4 * (A * σ / (4 * n)) := by field_simp
      have h₄ : P.s = 2 * (A * σ / (4 * n)) := by
        simp only [P]
        field_simp
        norm_num
      linarith
    · have h₁ : -P.s ^ 2 / (4 * σ ^ 2) = -(A / (4 * n)) ^ 2 := by
        simp only [P]
        field_simp
        norm_num
      rw [h₁, show P.Δ = ε * P.N from rfl, mul_pow 3, mul_pow ε, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right finsuppSingle_53 (pow_nonneg hN.le _)
  · have h₁ : c * (ν / b) ^ b = P.r * (P.N / b) ^ b := by
      rw [← hr, mul_assoc, ← mul_pow]
      congr 2
      simp only [P]
      ring
    rw [h₁]
    exact mul_le_mul_of_nonneg_left (cardLeVolume hN) hr₀.le

/-- 清除分母后证明条件 CardMaxSqrtCond。 -/
theorem cardMulNonneg : CardMaxSqrtCond := by
  intro B _ j n ε hε hε' hn hjn
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  have hn0Aux : (0 : ℝ) < n := by exact_mod_cast hn
  have hJBd2 : ∀ β, (j β : ℝ) + 1 ≤ n := fun β => by exact_mod_cast hjn β
  obtain ⟨hA₁, hAn, finsuppSingle_53⟩ := oneLeMaxSqrt b n hn hε hε₁
  have helimA := expLeCharpolyEq j n (maxSqrt b n ε) hjn
  have hA : 0 < maxSqrt b n ε := by linarith
  have hDivPos3 : 0 < maxSqrtExp b n ε := div_pos hε hA
  have hMaxSqrtEq : maxSqrtExp b n ε = ε / maxSqrt b n ε := rfl
  set A := maxSqrt b n ε with hAEqAdd
  set ν := maxSqrtExp b n ε with hν
  set c := (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hclAux : expMaxSqrt b n ε ≤ c := mul_le_mul_of_nonneg_right helimA (by positivity)
  have hcl0 : 0 < expMaxSqrt b n ε := by
    have h1 : 0 < Real.exp (-A ^ 2 / 2) / (2 * Real.pi * n) := by positivity
    exact mul_pos (pow_pos h1 _) (pow_pos (mul_pos hε hDivPos3) _)
  have hsum : (∑ β, ((j β : ℝ) + 1)) ≤ b * n := by
    calc (∑ β, ((j β : ℝ) + 1)) ≤ ∑ _β : B, (n : ℝ) := Finset.sum_le_sum fun β _ => hJBd2 β
      _ = b * n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  set D := ε ^ 2 * (expMaxSqrt b n ε * (ε * ν) ^ b) with hD
  have hD0 : 0 < D := mul_pos (pow_pos hε 2) (mul_pos hcl0 (pow_pos (mul_pos hε hDivPos3) _))
  set Y := (b * n : ℝ) / D with hY
  have hY0Aux : 0 ≤ Y := div_nonneg (by positivity) hD0.le
  have hMaxSqrtEqMax : maxSqrt_2 b n ε = max (5 * ν) (Real.sqrt Y) := rfl
  have kAux : 0 < maxSqrt_2 b n ε := lt_of_lt_of_le (by positivity : (0:ℝ) < 5 * ν) ((le_max_left (5 * ν) (Real.sqrt Y)).trans_eq hMaxSqrtEqMax.symm)
  have hMaxSqrtEqBy : Y ≤ maxSqrt_2 b n ε ^ 2 := by
    have h1 : Real.sqrt Y ≤ maxSqrt_2 b n ε := (le_max_right (5 * ν) (Real.sqrt Y)).trans_eq hMaxSqrtEqMax.symm
    have h2 := Real.sq_sqrt hY0Aux
    nlinarith [Real.sqrt_nonneg Y]
  have htail : (∑ β, ((j β : ℝ) + 1)) / maxSqrt_2 b n ε ^ 2 ≤ ε ^ 2 * (c * (ε * (ε / A)) ^ b) := by
    calc (∑ β, ((j β : ℝ) + 1)) / maxSqrt_2 b n ε ^ 2 ≤ (b * n : ℝ) / maxSqrt_2 b n ε ^ 2 :=
          div_le_div_of_nonneg_right hsum (by positivity)
      _ ≤ D := by
          rw [div_le_iff₀ (by positivity)]
          have hPowEqLtTwoPowSelf_2 : D * Y = b * n := by rw [hY]; field_simp
          nlinarith
      _ ≤ ε ^ 2 * (c * (ε * (ε / A)) ^ b) := by
          rw [hD, ← hMaxSqrtEq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hclAux (by positivity)) (by positivity)
  have htailAux_3 : 5 * (ε / A) ≤ maxSqrt_2 b n ε := by rw [← hMaxSqrtEq]; exact (le_max_left (5 * ν) (Real.sqrt Y)).trans_eq hMaxSqrtEqMax.symm
  have hvAux : 0 < (ν / b) ^ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · simp [h]
    · positivity
  refine ⟨hA, mul_pos hcl0 hvAux, fun σ hσ => ?_⟩
  obtain ⟨P, h1, h2, h3, h4, h5, h6Aux⟩ := charpolyEqEq_3 j hε hε' hn0Aux hJBd2 hA₁ hAn finsuppSingle_53 kAux htailAux_3 htail σ hσ
  refine ⟨P, h1, h2, h3, h4, h5, le_trans ?_ h6Aux⟩
  show expMaxSqrt b n ε * (ν / b) ^ b ≤ c * ((ε / A) / b) ^ b
  rw [← hMaxSqrtEq]
  exact mul_le_mul_of_nonneg_right hclAux hvAux.le

end Arithmetic.E.ConstantFamily
end
end

/- P.M95917 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS

namespace ManyCoeEquivFunOnFiniteSymmTheory
open APF.PPM.WittGeo.RPosPiUnivIccTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
variable (S : SrCan dep)

theorem subBound_75 {t t' : WCP.inrE dep → ℕ} (ht : t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ framePre (cellA S) (3 * S.P.Δ) S.P.Δ) : rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ rank (S.oneLeVal t') := by
  rw [frameIffMul (oneBound_81 S)] at ht ht'
  have pos : ∀ β, 0 < cellA S β := fun β => one_pos.trans_le (oneBound_81 S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.expLeRange t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.submodAux_35 * cellA S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, mulBoundAux_65 S, S.factorialBoundValuePosLe, show S.P.N ≤ S.submodAux_35 from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.submodAux_35 := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift

theorem framePreEq_14 (a : ℝ) :
    ∑ t ∈ framePre (cellA S) a S.P.Δ, rank (S.oneLeVal t) = rank (S.m.a.G.midFldGt (elimInrDep_7 S a)) := by
  simpa only [top_inf_eq] using (framePreEq_4 (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

theorem framePreLeCard_2 : ∑ t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ, rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤
    5 * Fintype.card (WCP.inrE dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  simp only [inf_comm _ S.cardEqLinMap]
  rw [← framePreEq_4 S.sub79]
  refine le_trans (powSucc (inf_le_inf_left _ (S.m.a.G.sSubLe ?_))) S.kernel
  intro d hd _ β
  linarith [(aLeComap hd β).2, mulBoundAux_65 S, S.factorialBoundValuePosLe, show S.P.N ≤ S.submodAux_35 from Nat.le_ceil _]

theorem framePreLeCard_3 {a : ℝ} (ha : 0 ≤ a) : (framePre (cellA S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (WCP.inrE dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 := by
  refine (insertLeSubfield (oneBound_81 S) ha (by linarith [S.factorialBoundValuePosLe])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (powBoundAux_126 (by linarith [S.factorialBoundValuePosLe]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.facBd]) (by linarith [cardLeOne S, cardNonneg S, S.ok.ε_pos])) S.valuePos_41.le

theorem cardLeFramePre_3 {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (WCP.inrE dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 ≤
      (framePre (cellA S) a S.P.Δ).card := by
  refine le_trans ?_ (cardLeFramePre (oneBound_81 S) ha (by linarith [S.factorialBoundValuePosLe]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (powBoundAux_143 _ (by linarith [S.factorialBoundValuePosLe]) (by linarith [cardDepLe S])
    (by linarith [S.ok.facBd])) S.valuePos_41.le

/-- 清除分母后证明与秩有关的存在性结论。 -/
theorem subLeMul_11 {η : ℝ} (hη : η = (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε) :
    ∃ t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ, |rank (S.oneLeVal t) - S.P.r / S.elimInrDep_6| ≤ 5 * η * (S.P.r / S.elimInrDep_6) ∧
      rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ 5 * η * (S.P.r / S.elimInrDep_6) := by
  have hΔ := S.factorialBoundValuePosLe
  have hN := mulBoundAux_65 S
  have hb := cardLeOne S
  have hb₀ := cardNonneg S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 := mul_pos (pow_pos (by linarith) _) S.valuePos_41
  have total : S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 * (S.P.r / S.elimInrDep_6) =
      S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep) := by field_simp [S.valuePos_41.ne']
  have up : 1 + 2 * Fintype.card (WCP.inrE dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (WCP.inrE dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6) ≤ (framePre (cellA S) a S.P.Δ).card :=
    fun a ha => by linarith [cardLeFramePre_3 S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine jLeRk (T₂ := framePre (cellA S) (3 * S.P.Δ) S.P.Δ) (m := fun t => rank (S.oneLeVal t))
    (k := fun t => rank (S.oneLeVal t ⊓ S.cardEqLinMap)) hV (div_pos S.ok.r_pos S.valuePos_41) (by linarith) (by linarith) hε
    (by linarith) (fun _ => valNonneg5 _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => subBound_75 S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [framePreLeCard_3 S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, framePreEq_14, hη]
    exact cardBound_67 le_rfl (by linarith)
  · rw [total, framePreEq_14, hη]
    exact cardBound_60 (by linarith) (by linarith)
  · rw [total]
    refine (framePreLeCard_2 S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end ManyCoeEquivFunOnFiniteSymmTheory

theorem depGeneralPosition : ArithConstantFamilyCond_11 := by
  intro ι _ _ dep S _
  show ∃ t, S.GeneralPositionA t (5 * (13 * (Fintype.card (WCP.inrE dep) : ℝ) + 1))
  obtain ⟨t, ht, mass, ker⟩ := ManyCoeEquivFunOnFiniteSymmTheory.subLeMul_11 S rfl
  rw [RPosPiUnivIccTheory.frameIffMul (RPosPiUnivIccTheory.oneBound_81 S)] at ht
  have back : S.elimInrDep_6 * (S.P.r / S.elimInrDep_6) = S.P.r := mul_div_cancel₀ _ S.valuePos_41.ne'
  have bound : S.elimInrDep_6 * (5 * ((13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε) * (S.P.r / S.elimInrDep_6)) =
      5 * (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.valuePos_41, back]
    exact mul_le_mul_of_nonneg_left mass S.valuePos_41.le
  · exact (mul_le_mul_of_nonneg_left ker S.valuePos_41.le).trans_eq bound

section matrixPowerSeries
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem valueNonneg_361 {S : SrCan dep} {t : WCP.inrE dep → ℕ} {C₀ : ℝ} (h : S.GeneralPositionA t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos

theorem submodMatrixLeLift (S : SrCan dep) {Z : S.Ω.Sub Unit} (h : S.X.psIdl S.P ≤ Z) :
    rank (Z ⊓ S.X.M S.P) - rank (S.X.smMat5 S.P) ≤ rank (S.m.lift Z) ∧
      rank (S.m.lift Z) ≤ rank (Z ⊓ S.X.M S.P) - rank (S.X.smMat5 S.P) + 2 * S.P.ε * S.X.analyticAtA S.P := by
  have lower := S.m.hLiftBound Z
  have upper := S.m.logLePow Z
  rw [inf_eq_right.2 (S.diffEventuallySubsetLe.trans h)] at lower upper
  have hε := S.ok.ε_pos
  have err : S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) ≤ S.P.ε * (2 * S.X.analyticAtA S.P) :=
    mul_le_mul (by nlinarith [ProbabilityMin.oneBound_44 S]) S.cardLeAnalyticAt_2
      (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.factorialBoundValuePosLe]) _)) hε.le
  exact ⟨lower, by linarith⟩

theorem analyticAtEqSub_2 (S : SrCan dep) : S.X.analyticAtA S.P = rank (S.X.M S.P) - rank (S.X.psIdl S.P) := by
  rw [MatZeroLocus.analyticAtA, RLat.rel, inf_eq_right.2 S.interSubsetLeftEventuallyLELe]
  rfl
end matrixPowerSeries

/-- 用多项式估计证明条件 ArithConstantFamilyCond_13。 -/
theorem depCount_2 : ArithConstantFamilyCond_13 := by
  intro countAux_10 ι _ _ dep C₀ S _ t ht
  have count := countAux_10 dep
  have hC : 0 ≤ isAdicIdeal2 (Fintype.card (WCP.inrE dep)) := by unfold isAdicIdeal2 cVImpl; positivity
  show |Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P| ≤
    2 * (isAdicIdeal2 (Fintype.card (WCP.inrE dep)) + (1 + isAdicIdeal2 (Fintype.card (WCP.inrE dep))) * |C₀| +
      10 * Fintype.card (WCP.inrE dep)) * S.P.ε * S.X.analyticAtA S.P
  -- 用 C 代表上式，随后只需处理这个新变量。
  generalize isAdicIdeal2 (Fintype.card (WCP.inrE dep)) = C at hC count ⊢
  obtain ⟨low, up⟩ := count S
  have hC₀ := valueNonneg_361 ht
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.analyticAtLeCard
  have hValBoundEq := ProbabilityMin.volumeLeAnalyticAt S
  have hε := S.ok.ε_pos
  have hε₁ := ProbabilityMin.oneBound_44 S
  have hr := S.ok.r_pos
  have hm : 0 ≤ rank (S.oneLeVal t) := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hC₀, S.cardEqPts]
  set V := volume.real (coeffCond (WCP.inrE dep) S.P.N)
  have hV : 0 ≤ V := measureReal_nonneg
  set E := S.P.ε * (S.P.r * V) with hE
  have hE0 : 0 ≤ E := by positivity
  have lower : S.P.r * V - C₀ * E ≤ V * (S.elimInrDep_6 * rank (S.oneLeVal t)) := by
    nlinarith [mul_le_mul_of_nonneg_left m₁ hV]
  have upper : (1 + C * S.P.ε) * (V * (S.elimInrDep_6 * rank (S.oneLeVal t))) ≤ S.P.r * V + (C + (1 + C) * C₀) * E := by
    have h₁ : V * (S.elimInrDep_6 * rank (S.oneLeVal t)) ≤ S.P.r * V + C₀ * E := by nlinarith [mul_le_mul_of_nonneg_left m₂ hV]
    have h₂ : C * C₀ * E * S.P.ε ≤ C * C₀ * E := mul_le_of_le_one_right (by positivity) hε₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + C * S.P.ε by positivity)]
  have scale : (C + (1 + C) * C₀ + 10 * Fintype.card (WCP.inrE dep)) * E ≤
      (C + (1 + C) * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (2 * S.X.analyticAtA S.P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hValBoundEq hε.le) (by positivity)
  have hCE : 0 ≤ (C + C * C₀) * E := by positivity
  have optionEquivLeftNeAeval := mul_le_mul_of_nonneg_right low hm
  have up' := mul_le_mul_of_nonneg_right up hm
  rw [abs_le]
  constructor <;> linarith

/-- 利用单调性证明条件 ArithConstantFamilyCond_8。 -/
theorem depCount : ArithConstantFamilyCond_8 := by
  intro countAux_10 ι _ _ dep C₀ S _ t ht
  have count := countAux_10 dep
  have hC : 0 ≤ maxAux_40 (Fintype.card (WCP.inrE dep)) := by unfold maxAux_40 cVImpl; positivity
  show rank (⊤ : S.m.N.Sub Unit) - rank (((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift (S.X.psIdl S.P) : S.m.N.Sub Unit) ≤
    (2 * (maxAux_40 (Fintype.card (WCP.inrE dep)) + 2 * |C₀| + 10 * Fintype.card (WCP.inrE dep)) + 2) *
      S.P.ε * S.X.analyticAtA S.P
  -- 用 C 代表上式，随后只需处理这个新变量。
  generalize maxAux_40 (Fintype.card (WCP.inrE dep)) = C at hC count ⊢
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := valueNonneg_361 ht
  have image := ProbabilityMin.ptsLeMatrixDep S t ht.high
  have top := (submodMatrixLeLift S (le_top (a := S.X.psIdl S.P))).2
  have bottomA := (submodMatrixLeLift S le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.interSubsetLeftEventuallyLELe] at bottomA
  have l₂ := (abs_le.1 S.analyticAtLeCard).2
  have hValBoundEq := ProbabilityMin.volumeLeAnalyticAt S
  have hε := S.ok.ε_pos
  have hr := S.ok.r_pos
  have hmkImpl : 0 ≤ rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) := sub_nonneg.2 (strictrank.monotone inf_le_left)
  have mk : S.P.r - 2 * C₀ * S.P.ε * S.P.r ≤ S.elimInrDep_6 * (rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap)) := by
    linarith [(abs_le.1 ht.mass).1, ht.ker]
  rw [abs_of_nonneg hC₀]
  set V := volume.real (coeffCond (WCP.inrE dep) S.P.N)
  have h₁ := mul_le_mul_of_nonneg_right low hmkImpl
  have h₂ := mul_le_mul_of_nonneg_left mk hV'
  have h₃ := mul_le_mul_of_nonneg_left V₂ hr.le
  have h₄ := mul_le_mul_of_nonneg_left V₁ (show 0 ≤ 2 * C₀ * S.P.ε * S.P.r by positivity)
  have scale : (C + 2 * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (S.P.r * V)) ≤
      (C + 2 * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (2 * S.X.analyticAtA S.P)) := by gcongr
  linarith [analyticAtEqSub_2 S]

theorem totDep : ArithConstantFamilyCond := by
  intro tot basAux ι _ _ dep C₀ S hS t ht Z hO hM
  have hC₂ : 0 ≤ maxAux_45 (sgEval dep) C₀ := by unfold maxAux_45 maxAux_40 cVImpl; positivity
  show |rank (S.existsAlgIndepOnInjective t Z) - (rank Z - rank (S.X.psIdl S.P))| ≤ (maxAux_30 (sgEval dep) C₀ + maxAux_45 (sgEval dep) C₀ + 2) * S.P.ε * S.X.analyticAtA S.P
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot dep C₀ S hS t ht)
  have completionE := basAux dep C₀ S hS t ht
  have elimNeZero := ProbabilityMin.subEq_41 S.matDep2 ((S.oneLeVal t).pow _) (S.m.lift Z)
  have below := strictrank.monotone (sup_le_sup_left (S.m.mono hO) (((S.oneLeVal t).pow _).sub34 S.matDep2))
  have above := strictrank.monotone (le_top (a := ((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift Z))
  obtain ⟨u₁, lamSm⟩ := submodMatrixLeLift S (le_top (a := S.X.psIdl S.P))
  obtain ⟨z₁, z₂⟩ := submodMatrixLeLift S hO
  rw [S.m.lift_top, top_inf_eq] at u₁ lamSm
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [subEqCard2] at elimNeZero
  have pos : 0 ≤ maxAux_45 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.analyticAtPos.le
  rw [SrCan.existsAlgIndepOnInjective, abs_le]
  constructor <;> linarith [analyticAtEqSub_2 S]

end Arithmetic.E.ConstantFamily
end
end

/- P.M51700 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS

/-- 逐步推得条件 ArithConstantFamilyCond_2。 -/
theorem depWide : ArithConstantFamilyCond_2 := by
  intro depAux_140 encardBoundDep encardBd2
  intro ι _ _ dep C₀ S hε t h z T θ hT
  have hτ := ProbabilityMono.submodGtAevalEq hT
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ with hIcoMem
  have below := S.subDepBound_3 h z T θ
  have hIioE := ProbabilityMono.leRflSubmodLe S t (ProbabilityMono.distSubmodLe S z T (show θ' ≤ θ by linarith))
  have triA := RLat.relBd4 (S.existsAlgIndepOnInjective t (S.subAux_73 z T θ)) (S.subDep t (S.submodDep_11 z T θ')) (S.subDep t (S.submodDep_11 z T θ))
  rw [RLat.supInfCommEq _ (S.subDep t (S.submodDep_11 z T θ')), RLat.subE3 below, RLat.subE3 hIioE] at triA
  simp only [subCardEq, ProbabilityMono.finrankEq_7, ProbabilityMono.finrankEqAevalEq] at triA
  have len := (abs_le.1 (depAux_140 dep C₀ S hε t h _ (S.leSupRightSupLeLe z T θ).1 (S.leSupRightSupLeLe z T θ).2)).2
  have szZMod := S.subLeFIff z T θ
  have flat := (abs_le.1 (ProbabilityMono.depLeCard S (fun β => eval3 (evalEqZero3 dep T) β)
    (θ + Fintype.card (WCP.inrE dep) * S.P.Δ))).2
  have cut := (ProbabilityMono.zModBound_5 S _ (c := θ + Fintype.card (WCP.inrE dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (encardBoundDep dep S _ θ' hτ)
  have low := ProbabilityMono.zModLeAnalyticAt h hτ θ'
  have high := encardBd2 dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : maxAux_22 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P = maxAux_28 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P +
      20 * (Fintype.card (WCP.inrE dep) : ℝ) * S.P.ε * S.X.analyticAtA S.P + maxAux_26 (sgEval dep) * S.P.ε * S.X.analyticAtA S.P +
      maxAux_35 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P + 2 * (2 * |C₀| * S.P.ε * S.X.analyticAtA S.P) := by
    simp only [maxAux_22, sgEval]; ring
  show _ ≤ maxAux_22 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P
  rw [split]
  linarith

/-- 用线性估计证明条件 ArithConstantFamilyCond_3。 -/
theorem depSubmod_3 : ArithConstantFamilyCond_3 := by
  intro depAux_140 encardBound_21 encardBd2
  intro ι _ _ dep C₀ S hε t h ω γ hω mulReal
  have hτ : ProbabilityMono.sm3 fun β : WCP.inrE dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, mulReal.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨mulReal.choose⟩)
  show _ ≤ maxAux_37 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P
  rw [RLat.supInfCommEq, RLat.subE3 (S.subDepBound_4 h ω γ), subCardEq, subCardEq, ProbabilityMono.finrankEq_7]
  have len := (abs_le.1 (depAux_140 dep C₀ S hε t h _ (S.leSupRightSupLeLe_2 ω γ).1 (S.leSupRightSupLeLe_2 ω γ).2)).2
  have szZMod := S.subLeAnalyticAt_2 ω γ
  have flat := (abs_le.1 (ProbabilityMono.depLeCard S (fun β => ω β.1.1) (γ - 1))).1
  have fueterPolyaConjectureStatement := (abs_le.1 (encardBound_21 dep C₀ S hε t h)).1
  have dim := mul_le_mul_of_nonneg_right (ProbabilityMono.cardLeFinrank_3 S ω γ) (CRL.padicNonneg (S.oneLeVal t))
  have high := encardBd2 dep C₀ S t h _ γ (γ - 1) hτ (by linarith)
  rw [subCardEq] at dim
  have split : maxAux_37 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P = maxAux_28 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P +
      20 * (Fintype.card (WCP.inrE dep) : ℝ) * S.P.ε * S.X.analyticAtA S.P + maxAux_30 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P +
      maxAux_35 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P := by
    simp only [maxAux_37, sgEval]; ring
  rw [split]
  linarith

section depAux_167
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem finrankEqCard_14 (S : SrCan dep) :
    Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N) = Fintype.card (toLexA S.p dep S.P.N) :=
  Module.finrank_eq_card_basis S.h.bas
theorem cardPos_13 (S : SrCan dep) : 0 < Fintype.card (toLexA S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [WCP.finsuppWt] using S.valPos7⟩⟩
theorem cardNonneg_11 (S : SrCan dep) (b b' : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) :
    0 ≤ relativeFinrank b b' ∧ relativeFinrank b b' ≤ Fintype.card (toLexA S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (midCl S.p) b' : ℝ) ≤ Module.finrank (midCl S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (midCl S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (toLexA S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq (finrankEqCard_14 S))
  rw [relativeFinrank]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (midCl S.p) b')]
theorem analyticAtFinrank_2 (S : SrCan dep) (t : WCP.inrE dep → ℕ)
    (b b' : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) {e : ℝ}
    (total : |Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P| ≤ e) :
    |relativeFinrank b b' * rank (S.oneLeVal t) -
      S.X.analyticAtA S.P * (relativeFinrank b b' / Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (toLexA S.p dep S.P.N) := Nat.cast_pos.2 (cardPos_13 S)
  obtain ⟨low, high⟩ := cardNonneg_11 S b b'
  have factor : relativeFinrank b b' * rank (S.oneLeVal t) - S.X.analyticAtA S.P * (relativeFinrank b b' / Fintype.card (toLexA S.p dep S.P.N)) =
      relativeFinrank b b' / Fintype.card (toLexA S.p dep S.P.N) *
        (Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P) := by
    field_simp
  rw [finrankEqCard_14 S, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
theorem analyticAtBound_2 (S : SrCan dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.analyticAtA S.P ≤ C' * S.P.ε * S.X.analyticAtA S.P := by
  gcongr
  exacts [S.analyticAtPos.le, S.ok.ε_pos.le]

theorem subDepLeMax_2 (depAux_144 : DepDepCondCond_2) (depAux_143 : DepDepCondCond_3) (dep : ι → ℕ) (C₀ : ℝ) (S : SrCan dep) (hS : S.P.ε ≤ 1)
    (t : WCP.inrE dep → ℕ) (ht : S.GeneralPositionA t C₀) (Z : S.Ω.Sub Unit)
    (b : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) (pair : S.Pair Z b) :
    (S.X.psIdl S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      RLat.rkDist (S.existsAlgIndepOnInjective t Z) (S.subDep t b) ≤ max (maxAux_22 (sgEval dep) C₀) (maxAux_37 (sgEval dep) C₀) * S.P.ε * S.X.analyticAtA S.P := by
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.leSupRightSupLeLe z T θ, (depAux_144 dep C₀ S hS t ht z T θ hT).trans (analyticAtBound_2 S (le_max_left _ _))⟩
  · exact ⟨S.leSupRightSupLeLe_2 ω γ, (depAux_143 dep C₀ S hS t ht ω γ h₁ h₂).trans (analyticAtBound_2 S (le_max_right _ _))⟩
end depAux_167

/-- 逐步推得条件 ArithConstantFamilyCond_7。 -/
theorem depMax : ArithConstantFamilyCond_7 := by
  intro depAux_141 depAux_144 depAux_143 depAux_140 encardBound_21
  intro ι _ _ dep S hS α Z b x y hx hy
  have hD : maxAux_15 (sgEval dep) = 6 * max (max (max (maxAux_22 (sgEval dep) (coeffEqF (sgEval dep))) (maxAux_37 (sgEval dep) (coeffEqF (sgEval dep))))
      (maxAux_28 (sgEval dep) (coeffEqF (sgEval dep)))) (maxAux_30 (sgEval dep) (coeffEqF (sgEval dep))) := rfl
  show _ ≤ maxAux_15 (sgEval dep) * (saMvP2 x + saMvP2 y) * S.P.ε * S.X.analyticAtA S.P
  rw [hD]
  set C := max (max (max (maxAux_22 (sgEval dep) (coeffEqF (sgEval dep))) (maxAux_37 (sgEval dep) (coeffEqF (sgEval dep))))
      (maxAux_28 (sgEval dep) (coeffEqF (sgEval dep)))) (maxAux_30 (sgEval dep) (coeffEqF (sgEval dep))) with hC
  obtain ⟨t, ht⟩ := depAux_141 dep S hS
  have encodeBd : ∀ a, S.Pair (Z a) (b a) → (S.X.psIdl S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      RLat.rkDist (S.existsAlgIndepOnInjective t (Z a)) (S.subDep t (b a)) ≤ C * S.P.ε * S.X.analyticAtA S.P := fun a pa =>
    have hp := subDepLeMax_2 depAux_144 depAux_143 dep _ S hS t ht _ _ pa
    ⟨hp.1, hp.2.trans (analyticAtBound_2 S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have addBd58 : ∀ Z', S.X.psIdl S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |rank (S.existsAlgIndepOnInjective t Z') - (rank Z' - rank (S.X.psIdl S.P))| ≤ C * S.P.ε * S.X.analyticAtA S.P := fun Z' h₁ h₂ =>
    (depAux_140 dep _ S hS t ht Z' h₁ h₂).trans (analyticAtBound_2 S (le_max_of_le_left (le_max_right _ _)))
  have mass := (encardBound_21 dep _ S hS t ht).trans (analyticAtBound_2 S (le_max_right _ _) : _ ≤ C * S.P.ε * S.X.analyticAtA S.P)
  have unifEqRoot := relEval (f := S.existsAlgIndepOnInjective t) (b := fun a => S.subDep t (b a)) (fun Z _ => S.liftInfMatrixDepEq t Z) addBd58
    (hx.mono fun a => encodeBd a) (hy.mono fun a => encodeBd a)
  have finrankDim_2 := analyticAtFinrank_2 S t (x.eval b) (y.eval b) mass
  have err : 0 ≤ C * S.P.ε * S.X.analyticAtA S.P := (abs_nonneg _).trans finrankDim_2
  have size : (1 : ℝ) ≤ saMvP2 x + saMvP2 y := by exact_mod_cast (oneBd17 x).trans (Nat.le_add_right ..)
  rw [S.relEqEval] at unifEqRoot
  calc _ ≤ _ := abs_sub_le _ (relativeFinrank (x.eval b) (y.eval b) * rank (S.oneLeVal t)) _
    _ ≤ 5 * (saMvP2 x + saMvP2 y) * (C * S.P.ε * S.X.analyticAtA S.P) + (saMvP2 x + saMvP2 y) * (C * S.P.ε * S.X.analyticAtA S.P) :=
      (add_le_add) unifEqRoot (finrankDim_2.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end Arithmetic.E.ConstantFamily
end
end

/- P.M73257 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS

section depAux_174
variable {B : Type} [Fintype B]

/-- 给出 volume.real (CoeffEvalH τ c' N') 的上界。 -/
theorem volumeBound_6 {τ : B → ℝ} {c c' N N' t : ℝ} (β : B) (ht : 0 ≤ t) (hN₀ : 0 ≤ N')
    (hc : c' ≤ c + τ β * t) (hN : N' ≤ N + t) :
    volume.real (CoeffEvalH τ c' N') ≤ volume.real (CoeffEvalH τ c N) + t * N' ^ (Fintype.card B - 1) := by
  classical
  let e : B → ℝ := Pi.single β (-t)
  let signE : Set (B → ℝ) := (fun x => x + e) ⁻¹' CoeffEvalH τ c N
  let thin : Set (B → ℝ) := Set.Icc 0 (Function.update (fun _ => N') β t)
  have hfarAux : volume signE = volume (CoeffEvalH τ c N) := measure_preimage_add_right _ _ _
  have consValFinOne : volume.real thin = t * N' ^ (Fintype.card B - 1) := by
    have hle : (0 : B → ℝ) ≤ Function.update (fun _ => N') β t := le_update_iff.mpr ⟨ht, fun _ _ => hN₀⟩
    rw [measureReal_def, Real.volume_Icc_pi_toReal hle]
    simp [Finset.prod_update_of_mem (Finset.mem_univ β), Finset.card_sdiff]
  have hsub : CoeffEvalH τ c' N' ⊆ signE ∪ thin := by
    intro x hx
    rcases le_total (x β) t with h | h
    · exact Or.inr ⟨hx.1, le_update_iff.mpr ⟨h, fun γ _ => (singleLeSumMemUnivMem τ c' N' x hx γ).2⟩⟩
    · refine Or.inl ⟨fun γ => ?_, ?_, ?_⟩
      · by_cases hγ : γ = β
        · subst hγ
          simpa [e] using h
        · simpa [e, hγ] using hx.1 γ
      · have h₁ : ∑ γ, (x + e) γ = ∑ γ, x γ - t := by
          simp [e, Finset.sum_add_distrib, sub_eq_add_neg]
        have := hx.2.1
        rw [h₁]
        linarith
      · have h₁ : ∑ γ, τ γ * (x + e) γ = ∑ γ, τ γ * x γ - τ β * t := by
          simp [e, mul_add, Finset.sum_add_distrib, sub_eq_add_neg, Pi.single_apply]
        have := hx.2.2
        rw [h₁]
        linarith
  have hfin : volume (signE ∪ thin) ≠ ⊤ :=
    measure_union_ne_top (hfarAux ▸ volumeNeTop τ c N) isCompact_Icc.measure_ne_top
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc volume.real (CoeffEvalH τ c' N') ≤ volume.real (signE ∪ thin) := measureReal_mono hsub hfin
    _ ≤ volume.real signE + volume.real thin := measureReal_union_le _ _
    _ = _ := by rw [consValFinOne, measureReal_def, hfarAux, measureReal_def]

theorem cardBound_305 [Nonempty B] {N s : ℝ} (hN : 0 < N) (hs : 0 ≤ s) (hsN : s ≤ N) :
    2 * s * (N + s) ^ (Fintype.card B - 1) ≤
      (2 * Fintype.card B) ^ Fintype.card B * (s / N) * volume.real (coeffCond B N) := by
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card B = b + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  have hvAux := cardLeVolume (B := B) hN
  have hb₀ : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc 2 * s * (N + s) ^ (Fintype.card B - 1) ≤ 2 * s * (2 * N) ^ (Fintype.card B - 1) := by
        gcongr
        linarith
    _ = s / N * (2 * N) ^ Fintype.card B := by
        rw [hb, Nat.add_sub_cancel, pow_succ]
        field_simp
    _ = (2 * Fintype.card B) ^ Fintype.card B * (s / N) * (N / Fintype.card B) ^ Fintype.card B := by
        rw [mul_right_comm, ← mul_pow, mul_comm (s / N)]
        congr 2
        field_simp
    _ ≤ _ := by gcongr

end depAux_174

theorem valueNonneg_315 (b : ℕ) : 0 ≤ cVImpl b := by unfold cVImpl; positivity

theorem unfoldAddMul : ArithConstantFamilyCond_5 := by
  intro B _ N s hN hs hsN
  unfold cVImpl
  refine ⟨?_, ?_⟩
  · rw [add_mul, one_mul]
    rcases isEmpty_or_nonempty B with hB | hB
    · have h : coeffCond B (N + s) ⊆ coeffCond B N := fun x hx => ⟨hx.1, by simpa using hN, hx.2.2⟩
      exact (measureReal_mono h (volumeNeTop _ _ _)).trans (le_add_of_nonneg_right (by positivity))
    · have h := volumeBound_6 (τ := 0) (c := 0) (c' := 0) (N := N) (N' := N + s) (t := 2 * s) hB.some
        (by positivity) (by positivity) (by simp) (by linarith)
      exact h.trans (add_le_add le_rfl (cardBound_305 hN hs hsN))
  · rintro τ c - ⟨β, hβ⟩
    have : Nonempty B := ⟨β⟩
    have h := volumeBound_6 (τ := τ) (c := c) (c' := c + s) (N := N) (N' := N + s) (t := 2 * s) β
      (by positivity) (by positivity) (by nlinarith) (by linarith)
    exact h.trans (add_le_add le_rfl (cardBound_305 hN hs hsN))

/-- 利用单调性证明条件 ArithConstantFamilyCond_4。 -/
theorem evalBoundDep : ArithConstantFamilyCond_4 := by
  intro evalBd ι _ _ dep S
  have hC := valueNonneg_315 (sgEval dep)
  have hb0Aux : (0 : ℝ) ≤ (Fintype.card (WCP.inrE dep) : ℝ) := Nat.cast_nonneg _
  refine ⟨volumeLePts (ProbabilityMin.oneLeLam S) (fun _ => le_rfl) 0 _, ?_⟩
  have hN := S.valPos7
  have hΔ : 8 ≤ S.P.ε * S.P.N := S.ok.variableChangeEq ▸ S.factorialBoundValuePosLe
  have isIntAdj72 : (Fintype.card (WCP.inrE dep) : ℝ) / S.P.N ≤
      (Fintype.card (WCP.inrE dep) : ℝ) * S.P.ε := by
    rw [div_le_iff₀ hN]
    nlinarith
  have hCardEqBy_51 : (Fintype.card (WCP.inrE dep) : ℝ) ≤ S.P.N := by
    have := (div_le_iff₀ hN).1 (isIntAdj72.trans (ProbabilityMin.cardBound_79 S))
    linarith
  refine (ptsLeVolume (ProbabilityMin.oneLeLam S) (τ := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 _).trans ?_
  rw [ProbabilityMin.coeffCondEq (by positivity)]
  refine mul_le_mul_of_nonneg_left
    ((evalBd (WCP.inrE dep) _ _ hN hb0Aux hCardEqBy_51).1.trans ?_) S.valuePos_41.le
  unfold isAdicIdeal2
  rw [mul_assoc]
  gcongr

/-- 利用单调性证明条件 ArithConstantFamilyCond_9。 -/
theorem evalBoundDep_2 : ArithConstantFamilyCond_9 := by
  intro evalBd ι _ _ dep S
  have hC := valueNonneg_315 (sgEval dep)
  have hb0Aux : (0 : ℝ) ≤ (Fintype.card (WCP.inrE dep) : ℝ) := Nat.cast_nonneg _
  set b : ℝ := ((Fintype.card (WCP.inrE dep) : ℕ) : ℝ) with hBEqMat
  set s := 4 * b * S.P.Δ with hs
  have hN := S.valPos7
  have hε := S.ok.ε_pos
  have hs' : s = 4 * (b * S.P.ε) * S.P.N := by rw [hs, S.ok.variableChangeEq]; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by rw [hs']; nlinarith [ProbabilityMin.cardBound_79 S]
  have hN' : 0 < S.P.N - s := by linarith
  have hle : volume.real (coeffCond (WCP.inrE dep) (S.P.N - s)) ≤
      volume.real (coeffCond (WCP.inrE dep) S.P.N) :=
    volumeBound le_rfl (by linarith)
  refine ⟨volume.real (coeffCond (WCP.inrE dep) (S.P.N - s)),
    volumeLePts (ProbabilityMin.oneLeLam S) (fun _ => le_rfl) 0 _, measureReal_nonneg, hle, ?_⟩
  have h := (evalBd (WCP.inrE dep) _ s hN' hs0 (by linarith)).1
  rw [sub_add_cancel] at h
  have hq : s / (S.P.N - s) ≤ 8 * b * S.P.ε := by
    rw [div_le_iff₀ hN']
    have : 8 * b * S.P.ε * (S.P.N / 2) ≤ 8 * b * S.P.ε * (S.P.N - s) := by gcongr; linarith
    linarith
  have h' : cVImpl (sgEval dep) * (s / (S.P.N - s)) * volume.real (coeffCond (WCP.inrE dep) (S.P.N - s)) ≤
      cVImpl (sgEval dep) * (8 * b * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N) := by gcongr
  have e : maxAux_40 (sgEval dep) = cVImpl (sgEval dep) * (8 * b) := rfl
  rw [e]
  linarith

theorem evalBoundDep_3 : ArithConstantFamilyCond_10 := by
  intro evalBd ι _ _ dep S τ c hτ
  have hC := valueNonneg_315 (sgEval dep)
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.factorialBoundValuePosLe]
  have hε := S.ok.ε_pos
  have cardBd2 := (evalBd (WCP.inrE dep) S.P.N (4 * Fintype.card (WCP.inrE dep) * S.P.Δ) S.valPos7
    (by positivity) (by linarith [ProbabilityMono.cardBound_75 S, S.valPos7])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (WCP.inrE dep) * S.P.Δ / S.P.N =
      4 * Fintype.card (WCP.inrE dep) * S.P.ε := by
    rw [S.ok.variableChangeEq, div_eq_iff S.valPos7.ne']
    ring
  rw [ratio] at cardBd2
  have injEqMap := mul_le_mul_of_nonneg_left cardBd2 S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (ProbabilityMono.volumeLeAnalyticAt_2 S)
    (show 0 ≤ cVImpl (sgEval dep) * (4 * Fintype.card (WCP.inrE dep) * S.P.ε) by positivity)
  have e : maxAux_26 (sgEval dep) = 8 * (Fintype.card (WCP.inrE dep) : ℝ) * cVImpl (sgEval dep) := rfl
  rw [e]
  unfold ProbabilityMono.zMod7
  linarith

/-- 利用单调性证明条件 ArithConstantFamilyCond_6。 -/
theorem cardBoundDep : ArithConstantFamilyCond_6 := by
  intro cardBd2 ι _ _ dep C₀ S t h τ c c' hτ hc
  have hC : 0 ≤ maxAux_26 (sgEval dep) := by
    unfold maxAux_26; have := valueNonneg_315 (sgEval dep); positivity
  have hε := S.ok.ε_pos
  have hl := S.analyticAtPos
  have count := mul_le_mul_of_nonneg_right (ptsLeVolume (w := fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2)
    (fun β => ProbabilityMin.oneLeLam S _) hτ.1 c S.P.N) (CRL.padicNonneg (S.oneLeVal t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (ProbabilityMono.mulBoundAux_122 h)).2 (measureReal_nonneg (μ := volume)
    (s := CoeffEvalH τ (c + Fintype.card (WCP.inrE dep)) (S.P.N + Fintype.card (WCP.inrE dep))))
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have opTgt := (ProbabilityMono.zModBound_5 S τ hc (N₁ := S.P.N + Fintype.card (WCP.inrE dep)) (by linarith)).trans
    (cardBd2 dep S τ c' hτ)
  have small : maxAux_26 (sgEval dep) * S.P.ε * S.X.analyticAtA S.P ≤ maxAux_26 (sgEval dep) * 1 * S.X.analyticAtA S.P := by
    gcongr; exact ProbabilityMono.oneBound_44 S
  have bound : ProbabilityMono.zMod7 S τ (c + Fintype.card (WCP.inrE dep))
      (S.P.N + Fintype.card (WCP.inrE dep)) ≤ (2 + maxAux_26 (sgEval dep)) * S.X.analyticAtA S.P := by
    linarith [ProbabilityMono.zModBd S τ c']
  have injEqMap := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold maxAux_35
  unfold ProbabilityMono.zMod7 ProbabilityMono.logLeRk SrCan.elimInrDep_6 at *
  rw [subCardEq] at count
  linarith

end Arithmetic.E.ConstantFamily
end
end

/- P.M84298 -/
section
section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCond
open APF APF.PPM.WCP MvPolynomial

def matrixAux_236 {A : Type} [CommRing A] (θ : A) : Matrix (Fin 2) (Fin 2) A := !![0, 1; 1, θ]

def PrimeCharPCond_50 (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T →
      ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P,
        WVD.elim2 B' m (l * T) ((l + c) * T) T P

def PrimeInfiniteCond (q s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p]
      (θ : Fin q → WittVector p K) (r T : ℕ),
    r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ submodAux_78 p K m θ r l T s

def PrimeCharPCond_31 (m N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p → ∀ (K : Type) [Field K] [CharP K p] (Q : psIdl K (depA 2 (m + 1)))
      (γ : ℝ),
    Q ≠ 0 → Q ∈ smDep2 p _ K 1 γ → γ ≤ N₁ → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧
        h.IsHomogeneous δ ∧ δ ≤ κ ∧
      grpOver p _ K h ∈ idealDep p (2 * ((2 : ℕ) * m) + 1 + (2 : ℕ)) Q

def arithmeticMonicCond_2 (q : ℕ) : ℕ := q + 4

def arithmeticMonicCond_4 (q : ℕ) : ℕ := 3 * q + 16

def arithmeticMonicCond_3 (q : ℕ) : ℕ := arithmeticMonicCond_2 q + 1 + 2 * arithmeticMonicCond_4 q

def arithmeticMonicCond (q : ℕ) : ℕ := arithmeticMonicCond_3 q + 3

def sizeDepthFactorial (q l : ℕ) : ℕ := 4 ^ ((l + arithmeticMonicCond_2 q + 1) / 2) - 1

def arithmeticMonicCond_5 (q l : ℕ) : ℕ :=
  (2 * (8 * (sizeDepthFactorial q l + 1) ^ 2 * (l + (arithmeticMonicCond_3 q + 2))) + 1) ^ (4 * sizeDepthFactorial q l + 2)

end Arithmetic.BinaryForms.MonicCond
end
end
end

/- P.M80774 -/
section
section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCond
open APF APF.PPM.WCP MvPolynomial

def PrimeWittVectorCond_27 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (S : Type) [CommRing S] [Algebra K S]
    (φ : psIdl K (depA 3 (m + 1)) →ₐ[K] S) (θ : WittVector p K) (e : ℕ),
    Pt.map (φ : psIdl K (depA 3 (m + 1)) →+* S) (finrankEqDep p K m θ e) =
      WVD.arActA (matrixAux_236 θ)
        ![Pt.map (φ : psIdl K (depA 3 (m + 1)) →+* S) (aevalId p (depA 3 (m + 1)) K) 1 ^ e *
            Pt.map (φ : psIdl K (depA 3 (m + 1)) →+* S) (aevalId p (depA 3 (m + 1)) K) 2,
          Pt.map (φ : psIdl K (depA 3 (m + 1)) →+* S) (aevalId p (depA 3 (m + 1)) K) 0]

def PrimeCharPCond_93 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (m q : ℕ)
    (θ : Fin q → WittVector p K) (μ₁ μ₂ T : ℕ) (Q : psIdl K (depA 2 (m + 1))),
    WVD.elim2 (fun v => matrixAux_236 (θ v)) m μ₁ μ₂ T (rename (fun v : inrE (depA 2 (m + 1)) => v.1) Q) →
    ∀ (v : Fin q) (e : ℕ), ¬ p ∣ e → ∀ (I : ProjH (depA 2 (m + 1))) (a : ProjH (depA 3 (m + 1))),
      a ∈ (ev K _ (finrankEqDep p K m (θ v) e) (D p K I Q)).support →
      μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * XNeZeroWt.wt p I ≤ a (succPos m)

def PrimeFinsuppCond : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (a : ProjH (depA 2 (m + 1))),
    idlEqP p 1 a = (Finsupp.weight (WVD.dep15 p) (a.mapDomain fun v : inrE (depA 2 (m + 1)) => v.1) :
            ℝ) / (p : ℝ) ^ m

def ArithMonicCondCond : Prop := ∀ q c m l : ℕ, PrimeCharPCond_50 2 q c m l → PrimeInfiniteCond q (c + 2) m l

end Arithmetic.BinaryForms.MonicCond

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCond
open APF APF.PPM.WCP MvPolynomial

def PrimeWittVectorCond_15 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ)
      (l T s : ℝ)
    (P : psIdl K (depA 2 (m + 1))) (I : ProjH (depA 2 (m + 1))),
    P ∈ submodAux_78 p K m θ r l T s → 2 * (m + 1) * idlEqP p 1 I ≤ T →
        D p K I P ∈ submodAux_78 p K m θ r l T (s + 1)

def PrimeWittVectorCond_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ)
      (l T s : ℝ)
    (P : psIdl K (depA 2 (m + 1))), P ∈ submodAux_78 p K m θ r l T s → P ≠ 0 →
    ∃ (P₁ : psIdl K (depA 2 (m + 1))) (γ : ℝ), P₁ ≠ 0 ∧ P₁ ∈ submodAux_78 p K m θ r l T s ∧
        P₁ ∈ smDep2 p _ K 1 γ

def FactorialCond : Prop :=
  ∀ q s m l κ : ℕ, PrimeInfiniteCond q s m l → PrimeCharPCond_31 m (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
    PrimeInfiniteCond_2 q (s + 1) l m κ

end Arithmetic.BinaryForms.MonicCond

end

end

section

namespace Arithmetic.BinaryForms.MonicCond

theorem zeroLe (hA : ArithMonicCondCond) (hC : FactorialCond)
    (naturalAux_51 : ∀ q l : ℕ, PrimeCharPCond_50 2 q (arithmeticMonicCond_3 q) (sizeDepthFactorial q l) l)
    (naturalAux_54 : ∀ m N : ℕ, 2 * m + 3 ≤ N → PrimeCharPCond_31 m N ((N + 1) ^ (4 * m + 2))) (q : ℕ) :
    IhCasesCond q (arithmeticMonicCond q) (sizeDepthFactorial q) (arithmeticMonicCond_5 q) := fun l =>
  hC q (arithmeticMonicCond_3 q + 2) (sizeDepthFactorial q l) l (arithmeticMonicCond_5 q l)
      (hA q (arithmeticMonicCond_3 q) (sizeDepthFactorial q l) l (naturalAux_51 q l))
    (naturalAux_54 _ _ (by nlinarith [Nat.zero_le ((sizeDepthFactorial q l + 1) ^ 2 * (l + arithmeticMonicCond_3 q))]))

end Arithmetic.BinaryForms.MonicCond

end

section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCond
open APF APF.PPM.WCP MvPolynomial

namespace PrimeWittVectorCond_27

theorem wittVectorEq_121 {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {σ : Type} {S : Type} [CommRing S]
    [Algebra K S]
    (φ : MvPolynomial σ K →ₐ[K] S) (θ : WittVector p K) :
    WittVector.map (φ : MvPolynomial σ K →+* S) (WittVector.map (C : K →+* MvPolynomial σ K) θ) =
      WittVector.map (algebraMap K S) θ := by
  ext n
  simp only [WittVector.map_coeff, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

end PrimeWittVectorCond_27

/-- 逐点验证条件 PrimeWittVectorCond_27。 -/
theorem finCasesArithAction : PrimeWittVectorCond_27 := by
  intro p _ K _ m S _ _ φ θ e
  funext i
  fin_cases i
  · simp [finrankEqDep, matrixAux_236, WVD.arActA, WVD.coeffEqSupp, Matrix.mulVec, dotProduct, Pt.map,
        Fin.sum_univ_two]
  · simp [finrankEqDep, matrixAux_236, WVD.arActA, WVD.coeffEqSupp, Matrix.mulVec, dotProduct, Pt.map,
        Fin.sum_univ_two,
      PrimeWittVectorCond_27.wittVectorEq_121]
    ring

end Arithmetic.BinaryForms.MonicCond

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCond
open APF APF.PPM.WCP MvPolynomial

namespace PrimeCharPCond_93

theorem mulEqOne_70 {A : Type} [CommRing A] (θ : A) :
    matrixAux_236 θ * !![-θ, 1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixAux_236]

end PrimeCharPCond_93

/-- 改写后证明条件 PrimeCharPCond_93。 -/
theorem infiniteOfInjective (hF : PrimeWittVectorCond_27) : PrimeCharPCond_93 := by
  intro p _ K _ _ _ m q θ μ₁ μ₂ T Q hP v e he I a ha
  have : Infinite (XNeZeroWt.BindD K m) :=
    Infinite.of_injective _ (algebraMap K (XNeZeroWt.BindD K m)).injective
  refine XNeZeroWt.mLeSuccPos ?_ ha
  have hNeA : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : inrE (depA 3 (m + 1))) ≠ succPos m :=
    fun l hl h => hl (congrArg (fun w : inrE (depA 3 (m + 1)) => w.1.1) h)
  rw [sfE, hF p K m _ (XNeZeroWt.polynomialMapAlgHom K m) (θ v) e]
  refine XNeZeroWt.polynomialDvdArithAction hP v (PrimeCharPCond_93.mulEqOne_70 (θ v)) he ?_ ?_ ?_ I
  · rw [XNeZeroWt.aevalEqEqSuccPos_3]; exact XNeZeroWt.succPosEqPoly
  · rw [XNeZeroWt.aevalEqEqSuccPos_3]; exact XNeZeroWt.evalNeZero_16 (hNeA 2 (by decide))
  · rw [XNeZeroWt.aevalEqEqSuccPos_3]; exact XNeZeroWt.evalNeZero_16 (hNeA 0 (by decide))

end Arithmetic.BinaryForms.MonicCond

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCond
open APF APF.PPM.WCP MvPolynomial

/-- 清除分母后证明条件 PrimeFinsuppCond。 -/
theorem castNeZeroOut : PrimeFinsuppCond := by
  intro p _ m a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [idlEqP, natBd, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [WVD.dep15, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow,
      pow_succ]
  field_simp

end Arithmetic.BinaryForms.MonicCond

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCond
open APF APF.PPM.WCP MvPolynomial

/-- 逐步推得条件 ArithMonicCondCond。 -/
theorem mulLeMulRightSupp (hL : PrimeCharPCond_93) (hD : PrimeFinsuppCond) : ArithMonicCondCond := by
  intro q c m l hc p _ K _ _ _ θ r T hr hT
  obtain ⟨P, hP⟩ := hc p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (fun v => matrixAux_236 (θ v))
  obtain ⟨Q, rfl⟩ := XNeZeroWt.elimInrIffLab hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hT0Aux : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), ?_⟩
  simp only [submodAux_78, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨depIffSupp.2 fun a ha => ?_, fun v e he torsionPoints_2 => ?_⟩
  · have hinj : Function.Injective fun v : inrE (depA 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hP.deg _ (by rw [support_rename_of_injective hinj]; exact
                             Finset.mem_image_of_mem _ ha)
    rw [hD, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · simp only [submodAux_85, Submodule.mem_iInf, Submodule.mem_comap]
    intro I
    refine (mem_restrictSupport_iff K).2 fun a ha => ?_
    have h := hL p K m q θ _ _ _ Q hP v e (Nat.not_dvd_of_pos_of_lt he (torsionPoints_2.trans_lt hr)) I a ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg hT0Aux (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [XNeZeroWt.sum14, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _),
        div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end Arithmetic.BinaryForms.MonicCond

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCond
open APF APF.PPM.WCP MvPolynomial

namespace PrimeWittVectorCond_15

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

/-- 改写后证明和的归属条件。 -/
theorem addMembership_28 {θ : WittVector p K} {e : ℕ} {g : ℝ} {P : psIdl K (depA 2 (m + 1))}
    (h : P ∈ submodAux_85 p K m θ e g) (I : ProjH (depA 2 (m + 1))) :
    D p K I P ∈ submodAux_85 p K m θ e (g - (e + m + 1) * idlEqP p 1 I) := by
  simp only [submodAux_85, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
      Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro J
  rw [← mul_apply_eq_comp, mulEqDep, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hdegAux : idlEqP p 1 L = idlEqP p 1 J + idlEqP p 1 I := by
    have htwAux : domDeg p L = domDeg p J + domDeg p I := by simpa using hL
    simp only [depE, htwAux, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hL' := h L
  rw [sm101, mem_restrictSupport_iff] at hL' ⊢
  intro a ha
  refine le_trans (le_of_eq ?_) (Set.mem_ofPred_eq ▸ hL' ha)
  rw [hdegAux]; ring

end PrimeWittVectorCond_15

open PrimeWittVectorCond_15 in
/-- 逐步推得条件 PrimeWittVectorCond_15。 -/
theorem degreeNonnegZeroLeOne : PrimeWittVectorCond_15 := by
  intro p _ K _ m q θ r l T s P I hP hI
  have hI0 : 0 ≤ idlEqP p 1 I := degNonneg (fun _ => zero_le_one) I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  simp only [submodAux_78, Submodule.mem_inf, Submodule.mem_iInf] at hP ⊢
  obtain ⟨hd, hvAux⟩ := hP
  refine ⟨?_, fun v e he torsionPoints_2 => ?_⟩
  · have h := depMem I hd
    rw [depIffSupp] at h ⊢
    intro a ha
    refine (h a ha).trans ?_
    nlinarith
  · have h := addMembership_28 (hvAux v e he torsionPoints_2) I
    simp only [submodAux_85, Submodule.mem_iInf, Submodule.mem_comap] at h ⊢
    intro J
    have hJA := h J
    rw [sm101, mem_restrictSupport_iff] at hJA ⊢
    intro a ha
    refine le_trans ?_ (Set.mem_ofPred_eq ▸ hJA ha)
    have heAux : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2 * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) * idlEqP p 1 I ≤ 2 * (m + 1) * e * idlEqP p 1 I :=
        mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * idlEqP p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    nlinarith

end Arithmetic.BinaryForms.MonicCond

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCond
open APF APF.PPM.WCP MvPolynomial

namespace FactorialCond

theorem addLePow_13 {m : ℕ} {x : ℝ} (hx : x ≤ 2 * (2 * (m : ℝ)) + 1 + 2) :
    2 * ((m : ℝ) + 1) * x ≤ 8 * ((m : ℝ) + 1) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))
  nlinarith

end FactorialCond

/-- 在给定条件下推出 FactorialCond。 -/
theorem supportNonemptySubmod : ∀ (_ : PrimeWittVectorCond_15) (_ : PrimeWittVectorCond_2), FactorialCond := by
  intro hD hI q s m l κ hm hκ p _ K _ _ _ θ r _ hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K θ r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := hI p K m q θ r _ _ _ P hP hP0
  have hExpLeN : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := depIffSupp.1 (Submodule.mem_inf.1 h1).1 a ha
    rw [depIffSupp2.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, listHeightLog, hh, hδ, hCardEqPowMem⟩ := hκ p hp K P₁ γ h0 hγ hExpLeN
  refine ⟨h, δ, listHeightLog, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (rMemSm hγ (grpDep (fun _ => Nat.succ_pos m) hh) hCardEqPowMem)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have valuationSubringAux_116 := hD p K m q θ r _ _ _ P₁ I h1 (by
    push_cast at hIc ⊢
    exact FactorialCond.addLePow_13 hIc)
  simpa using valuationSubringAux_116

end Arithmetic.BinaryForms.MonicCond

end

end

section

namespace Arithmetic.BinaryForms.MonicCond

def ArithMonicCondCond_5 : Prop :=
  ∀ q : ℕ, 8 * (q + 1) * 2 ≤ 2 ^ arithmeticMonicCond_2 q ∧ 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((arithmeticMonicCond_2 q + 1) * 2) ≤
      2 ^ arithmeticMonicCond_4 q

end Arithmetic.BinaryForms.MonicCond

end

section

namespace Arithmetic.BinaryForms.MonicCond

namespace ArithMonicCondCond_5

theorem addLeLog_4 (q : ℕ) : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self

end ArithMonicCondCond_5

theorem unfoldMulLeMulLeft : ArithMonicCondCond_5 := by
  intro q
  have h := ArithMonicCondCond_5.addLeLog_4 q
  unfold arithmeticMonicCond_2 arithmeticMonicCond_4
  constructor
  · calc 8 * (q + 1) * 2 = 16 * (q + 1) := by ring
      _ ≤ 16 * 2 ^ q := Nat.mul_le_mul_left 16 h
      _ = 2 ^ (q + 4) := by ring
  · calc 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((q + 4 + 1) * 2) = (q + 1) * 2 ^ (2 * q + 16) := by ring
      _ ≤ 2 ^ q * 2 ^ (2 * q + 16) := Nat.mul_le_mul_right _ h
      _ = 2 ^ (3 * q + 16) := by ring

end Arithmetic.BinaryForms.MonicCond

end
end

/- P.M26213 -/
section
namespace Arithmetic.E
open modularCard AbcStatement

namespace LamStmt

/-- 将加法移到幂塔底层，证明数值只会增大。 -/
theorem towerBoundAux_2 (h y c : ℕ) : tower h y + c ≤ tower h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos ih)
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ tower h y := Nat.two_pow_pos _
    rw [tower, pow_add]
    nlinarith

/-- 对幂塔的层数归纳，证明它随初值单调。 -/
theorem monotoneTower (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : tower h y ≤ tower h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (towerBoundAux_2 h y c)

/-- 以初值给出幂塔的下界。 -/
theorem yLeTower (h y : ℕ) : y ≤ tower h y := by
  simpa using (Nat.le_add_left y _).trans (towerBoundAux_2 h 0 y)

/-- 用附加两层指数的幂塔作上界，并保留可调整的偏移量。 -/
def BelowA (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ tower h (y + c)

variable {h y c c' a b : ℕ}

/-- 增大偏移量时，原来的上界条件仍然成立。 -/
theorem BelowA.mono (ha : BelowA h y c a) (hc : c ≤ c') : BelowA h y c' a :=
  ha.trans (monotoneTower (h + 2) (Nat.add_le_add_left hc y))
/-- 较小的数沿用较大的数的幂塔界。 -/
theorem BelowA.lam2 (ha : BelowA h y c a) (hb : b ≤ a) : BelowA h y c b := hb.trans ha
/-- 把一次指数的上界嵌入两层指数的界。 -/
theorem belowAux (ha : a ≤ 2 ^ (y + c)) : BelowA h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (yLeTower (h + 1) _))
/-- 初值至少为二十时可吸收不超过二的二十次幂的常数。 -/
theorem belowBelow (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) : BelowA h y 0 a :=
  belowAux (ha.trans (Nat.pow_le_pow_right two_pos hy))
/-- 以幂指数作为偏移量的增量，控制已有界的数的乘方。 -/
theorem BelowA.pow (ha : BelowA h y c a) (e : ℕ) : BelowA h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_
      (Nat.pow_le_pow_right two_pos (towerBoundAux_2 h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
/-- 取两个偏移量的最大值再加二，控制乘积。 -/
theorem BelowA.mul (ha : BelowA h y c a) (hb : BelowA h y c' b) : BelowA h y (max c c' + 2) (a * b) :=
  (BelowA.pow (a := 2 ^ 2 ^ tower h (y + max c c')) le_rfl 2).lam2
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)
/-- 放宽公共的偏移量以控制和。 -/
theorem BelowA.add (ha : BelowA h y c a) (hb : BelowA h y c' b) :
    BelowA h y (max c c' + 2) (a + b) := by
  refine (BelowA.pow (a := 2 ^ 2 ^ tower h (y + max c c')) le_rfl 2).lam2
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)
/-- 把偏移量并入初值，保持原幂塔不变。 -/
theorem BelowA.isTranscendenceBasisA (ha : BelowA h y c a) : BelowA h (y + c) 0 a := ha

variable (hy : 20 ≤ y) {k : ℕ} (hk : BelowA h y 0 k)
include hy hk

omit hy hk

end LamStmt
open LamStmt

end Arithmetic.E
end

/- P.M43995 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)

private theorem relEqZero_4 {𝔏 : Type} [Lattice 𝔏] [RLat 𝔏] {a b : 𝔏} (hab : a ≤ b) : RLat.rel a b = 0 := by
  simp [RLat.rel, inf_eq_left.mpr hab]

/-- 逐步推得条件 ArithOrderReductionHypotheses_9。 -/
theorem unfoldAtom : ArithOrderReductionHypotheses_9 := by
  unfold ArithOrderReductionHypotheses_9 ArithOrderReductionHypotheses_10
  intro hIntegrableOnEqBy hOneEq_19 ep3 _ atomAux_2 hRS hW ruleAux_2 T s m dp w ε L hH hε hw r hr f hf
  set S := L.ev T true r.S
  set K := L.ev T false (r.K T.o)
  set P := L.ev T false f.P
  set O := L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set aevalMemSubmod_2 := L.ev T true (.atom (.t r.z {f.ϖ} r.θ))
  set c := dp r.z f.ϖ * (f.g * s.N)
  obtain ⟨-, hRuleUnfold⟩ := hRS T hH.wf r hr
  obtain ⟨hMatrixEq_10, hRules_4⟩ := hRuleUnfold f hf
  have hLeRflEq_9 : saMvP2 f.P ≤ T.k := ((hW T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have hRules := ep3 T s m hH f.P hMatrixEq_10
  have hAtomEq := ep3 T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨hRules_4, hH.wf.zero⟩
  have hm : 1 ≤ m := le_trans hH.wf.card.2.2 hH.k
  have htLeRk : saMvP2 (up T s false f.P) + saMvP2 (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w := by
    have h1 := atomAux_2 T s m hH false f.P
    have h2 := atomAux_2 T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    have h3 : saMvP2 (sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)) : sm6 (Arithmetic.IhCases T.ι T.V)) = 1 := rfl
    have h4 : 7 * m ^ 2 * saMvP2 f.P ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ (hLeRflEq_9.trans hH.k)
    have h5 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    rw [h3] at h2
    calc _ ≤ 7 * m ^ 2 * saMvP2 f.P + 7 * m ^ 2 * 1 := Nat.add_le_add h1 h2
      _ ≤ 7 * m ^ 2 * m + 7 * m ^ 2 * m := Nat.add_le_add h4 h5
      _ = 14 * m ^ 3 := by ring
      _ ≤ w := hw
  have e1 := L.addBd25 r hr f hf S (P ⊓ O) K
  have e2 := L.finBd2 r hr f hf (P ⊓ O) K
  have hValueEq_4 : P ⊓ O ≤ K := (ruleAux_2 T s L.val r).2 f hf
  rw [relEqZero_4 hValueEq_4, mul_zero] at e2
  have e3A := L.valLeAdd r hr f hf (up T s false f.P) (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have e4 := L.addBd25 r hr f hf S aevalMemSubmod_2 O
  have e5 := L.finBd2 r hr f hf S P
  have e6 := L.finBd2 r hr f hf S aevalMemSubmod_2
  have e7A := hOneEq_19 T s m dp w ε L hH hε hw r hr f hf
  have e8 := hIntegrableOnEqBy T s m dp w ε L hε none _ _ hRules hAtomEq htLeRk
  change L.ixA r f S (P ⊓ O) ≤ L.ixA r f S P + L.ixA r f S O + L.io P O at e3A
  change L.io P O ≤ 3 * w * ε at e8
  change L.ixA r f S K ≤ c * (RLat.rel S P + RLat.rel S aevalMemSubmod_2) + 10 * w * ε
  rw [mul_add]
  linarith

end Arithmetic.E.AtomRulesTh
end
end

/- P.M24715 -/
section
namespace Arithmetic.E.AtomRulesTh
open APF

/-- 用反证法证明条件 ArithCond_181。 -/
theorem eqZeroOrPos : ArithCond_181 := by
  intro k F m C γ l₀ hk hm depAux_134 hC0Aux hC hValueNonneg_24 hγ
  subst hm
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hKpAux : (0:ℝ) < k := by linarith
  have hK0 : (k:ℝ) ≠ 0 := ne_of_gt hKpAux
  have hFactorialEqFactorialPos : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; norm_num at depAux_134
    · exact h0
  have hF : (1:ℝ) ≤ F := by exact_mod_cast hFactorialEqFactorialPos
  have hl : 0 < l₀ := by
    by_contra hl; push Not at hl
    nlinarith
  push_cast
  have habs : |C - γ| ≤ 3 * (k:ℝ) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hX : |C - γ| + 2 * C ≤ 9 * (k:ℝ) ^ 2 := by nlinarith
  have subgroupAux_124 : (k:ℝ) ^ 3 ≤ (k:ℝ) ^ 4 := by nlinarith [pow_nonneg hKpAux.le 3]
  have h1 : (|C - γ| + 2 * C) * (1 / (20 * (k:ℝ) ^ 4)) ≤ 1 / (2 * k) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hX (show (0:ℝ) ≤ 2 * k by linarith)]
  have h2 : 1 / (2 * (k:ℝ) * F) / l₀ ≤ 1 / (2 * k) := by
    rw [div_div]
    apply one_div_le_one_div_of_le (by linarith)
    nlinarith
  have h3 : 1 / (2 * (k:ℝ)) + 1 / (2 * k) = 1 / k := by
    rw [← add_div]; rw [div_eq_div_iff (by linarith) hK0]; ring
  linarith

theorem eqZeroOrPosLeSelfPow : ArithCond_141 := by
  intro k F m A spanList hk hm hA hs hFs
  have hFactorialEqFactorialPos : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; norm_num at hFs
    · exact h0
  subst hm
  have hF : (1:ℝ) ≤ F := by exact_mod_cast hFactorialEqFactorialPos
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [Nat.le_self_pow (by norm_num : (4:ℕ) ≠ 0) k, Nat.one_le_pow 4 k hk]
  · nlinarith
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2 * k by linarith) (show (0:ℝ) ≤ F by linarith)]
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2 * k by linarith) (show (0:ℝ) ≤ F * spanList by linarith)]

/-- 用反证法证明条件 ArithCond_182。 -/
theorem eqZeroOrPos_2 : ArithCond_182 := by
  intro k F m p spanList σ hk hm hFs hs hσ hp
  have hFactorialEqFactorialPos : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; norm_num at hFs
    · exact h0
  subst hm
  push_cast at hσ
  have hF : (1:ℝ) ≤ F := by exact_mod_cast hFactorialEqFactorialPos
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hsN : 0 < spanList := by
    by_contra h; push Not at h; nlinarith
  have hKLeF : (2:ℝ) * k ≤ 2 * k * F := by nlinarith
  have hσ2 : (2:ℝ) ≤ σ := by linarith
  have hSBound_9 : spanList * (2 * k * F) ≤ spanList * σ := mul_le_mul_of_nonneg_left hσ hsN.le
  have hk1Aux : (k:ℝ) ≤ spanList * σ := by
    nlinarith [mul_le_mul_of_nonneg_left hFs (show (0:ℝ) ≤ 2 * k by linarith)]
  have hle : spanList * σ ≤ σ := by nlinarith
  refine ⟨hk1Aux, ?_, ?_, ?_⟩
  · have := pow_le_pow_left₀ (by linarith) hle 3
    linarith
  · have h3 : σ ≤ σ ^ 3 := by nlinarith [mul_nonneg (show (0:ℝ) ≤ σ by linarith) (show (0:ℝ) ≤ σ - 1 by linarith)]
    have : (k:ℝ) < p := by linarith
    exact_mod_cast this
  · nlinarith

end Arithmetic.E.AtomRulesTh
end
