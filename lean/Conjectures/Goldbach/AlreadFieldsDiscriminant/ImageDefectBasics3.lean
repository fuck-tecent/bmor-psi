import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesFormSteps
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ModuleRealizations3
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ArtinHasseExponentials2
import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesAbcConstants3

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
-/

/- P.M24598 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA
namespace SubmTopCond
variable {p : ℕ} [Fact p.Prime]
/-- 逐点验证OrthonormalCond。 -/
theorem matrixTop {𝒜 σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : WittField p) {M : Matrix σ 𝒜 (WittField p)}
    (hM : OrthonormalCond M) :
    OrthonormalCond (matrixAux_83 top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold OrthonormalCond at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → ResGeo.PFC p := fun γ => g γ + ∑ β, if bot β =
      γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrixAux_83, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum,
        apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this
/-- 用外延性验证Matrix.of恒等式。 -/
theorem matrixEq_595 {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (f : R →+* WittField p)
    (top bot : B → σ) (c : R) (w : σ → 𝒜 → R) :
    (Matrix.of fun α l => f (matrixAux_31 top bot (fun _ => c) w α l)) =
      matrixAux_83 top bot (f c) (Matrix.of fun α l => f (w α l)) := by
  ext α l
  simp [matrixAux_31, matrixAux_83, map_add, map_sum, apply_ite f, map_mul]
end SubmTopCond
/-- 由多项式不等式推出该结论。 -/
theorem topBot_6 : HeightTransferCond_13 := by
  intro parAux_21 typCond_2 hRed A n S 𝒜 σ _ _ _ _ B _ Z w a top bot k R H N z C s e p m X T μ hinj hint hμ
      hsN hH hX hT hrep
  refine (parAux_21 S).mono ((parAux_21 S).and hrep (hRed S C s X T hsN hH hX hT)) le_rfl ?_
  rintro P hP ⟨⟨hfr, hvAux⟩, hunitAux_12, hunit, hred⟩
  have hMatrixEq_102 : OrthonormalCond (matrixAux_83 top bot (P.2 s) (Matrix.of fun α l => P.2 (w α l))) :=
    SubmTopCond.matrixTop hinj _ hfr
  have hFrMembership : MatrixCond_2 P (matrixAux_31 top bot (fun _ => s) w) := by
    unfold MatrixCond_2
    rw [SubmTopCond.matrixEq_595]
    exact hMatrixEq_102
  refine ⟨hFrMembership, fun E hE => ?_⟩
  have hU := hE.1
  have cont := S.cont P hP
  set M : Matrix σ 𝒜 (WittField P.1) := Matrix.of fun α l => P.2 (w α l) with hM
  set y : Fin k → (A.rkBd P).M.F := fun v =>
      S.ξ P.1 E (matrixAux_83 top bot ((N v : ℤ) : WittField P.1) M) a with cardAux_146
  set Y := S.ξ P.1 E (matrixAux_83 top bot (P.2 s) M) a with hKAlgebraMap
  have hy : ∀ v, S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl)) w) a P E = y v := fun v => by
    simp only [cardAux_146, SubRead.mvPEqEval, SubmTopCond.matrixEq_595, map_intCast, hM]
  have hY : S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) a P E = Y := by
    simp only [hKAlgebraMap, SubRead.mvPEqEval, SubmTopCond.matrixEq_595, hM]
  have hValuationEqBy_4 : S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) ((k : ℝ≥0) • a) P E = (k : ℝ≥0) • Y := by
    simp only [hKAlgebraMap, SubRead.mvPEqEval, SubmTopCond.matrixEq_595, hM]
    exact cont.matNeZero.smul _ _ _ _ hU hMatrixEq_102
  set r := valLtOne S a 0 with aevalCoeff_6
  have logAux_151 : radius Y = r := hY ▸ ((typCond_2 S P _ E hP hFrMembership hU).metric a a).2.1
  have hny : ∀ v, radius (y v) = r := fun v => hy v ▸ ((typCond_2 S P _ E hP (hvAux v).1 hU).metric a a).2.1
  have hn0Aux : radius (S.ξ P.1 E M a) = r := ((typCond_2 S P w E hP hfr hU).metric a a).2.1
  have hu : ∀ v, dist (A.reduceFil P (z v)) (y v) ≤ e := fun v => hy v ▸ (hvAux v).2 E hE
  have hInjectiveEqAlgebraMap : Function.Injective fun v => oneCl (N v : ZMod P.1) :=
      CombToNNRealThry.injGtMod.comp hunitAux_12
  have evalBd := (distBd22 P.1 hInjectiveEqAlgebraMap (fun v => A.reduceFil P (z v)) y (onePointSubfield_2 (P.2 s))).1
  have normLeMul := (distBd22 P.1 hInjectiveEqAlgebraMap y y (onePointSubfield_2 (P.2 s))).2
  set h := evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) y (onePointSubfield_2 (P.2 s)) with hh
  have hPolyMembership := cont.evalEqMap E M a top bot k N y (P.2 s) hU hfr hinj hint hunitAux_12 hunit
  have hd : ∀ v, dist (y v) (S.ξ P.1 E (matrixAux_83 top bot (N v : WittField P.1) M) a) = 0 :=
      fun v => dist_self _
  simp only [hd, sub_zero, hn0Aux, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hPolyMembership
  have hip : k * r ^ 2 - μ ≤ cPair h Y := by nlinarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hAddBd20 : radius h ≤ k * r := normLeMul.trans_eq (by simp [hny])
  have hfarAux : dist h ((k : ℝ≥0) • Y) ≤ √(2 * k * μ) := by
    apply Real.le_sqrt_of_sq_le
    rw [RMA.intIoi, RMA.val3, RMA.matE2, logAux_151, NNReal.coe_natCast]
    have := pow_le_pow_left₀ (valNN h) hAddBd20 2
    nlinarith
  have hsum : ∑ v, dist (A.reduceFil P (z v)) (y v) ≤ k * e :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  rw [hValuationEqBy_4]
  calc dist (A.reduceFil P (C.fiber s)) ((k : ℝ≥0) • Y)
      ≤ dist (A.reduceFil P (C.fiber s)) (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (z v))
          (onePointSubfield_2 (P.2 s))) +
        dist (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (z v))
            (onePointSubfield_2 (P.2 s))) h +
        dist h ((k : ℝ≥0) • Y) := dist_triangle4 _ _ _ _
    _ ≤ k * e + √(4 * (k * R) * S.η) + √(2 * k * μ) := by linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
section
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.TypCond_2
open APF APF.Ultralimits RMA
open Arithmetic.E.UFRep (SmLiftH)
/-- 改写后证明y.mom1为零。 -/
theorem valEqZero158 {L : Type} [CRL L] {y : L2F L} (h : PPM.SubEqCases y) : y.mom1 = 0 := by
  rw [L2F.mom1, h]
  exact integral_id_gaussianReal
/-- 由多项式不等式推出幂的上界。 -/
theorem maxLePow_4 {A : ℝ} (hA : 0 < A) (t : ℝ) : max (|t| - A) 0 ^ 2 ≤ t ^ 4 / A ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have e : t ^ 4 = |t| ^ 2 * |t| ^ 2 := by rw [sq_abs]; ring
  rcases le_total (|t| - A) 0 with h | h
  · rw [max_eq_right h]
    have : (0 : ℝ) ≤ t ^ 4 := by positivity
    nlinarith
  · rw [max_eq_left h, e]
    have h₁ : (|t| - A) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ h (by linarith) 2
    have h₂ : A ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ hA.le (by linarith) 2
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)
/-- 由线性关系推出距离的上界。 -/
theorem distBound_41 {L : Type} [CRL L] {y : L2F L} (h : PPM.SubEqCases y) {A : ℝ≥0}
    (hA : 0 < A) :
    dist (y.truncate A) y ≤ 2 * radius y ^ 2 / A := by
  have hA' : (0 : ℝ) < A := hA
  have sq := L2F.distEqMax A y
  rw [show y.rankMes = _ from h, PPM.valAuxL.gsRealId2 (radius y),
    integral_map (by fun_prop) (by fun_prop)] at sq
  have bound : ∫ z, max (|radius y * z| - A) 0 ^ 2 ∂gaussianReal 0 1 ≤ ∫ z,
      radius y ^ 4 / A ^ 2 * z ^ 4 ∂gaussianReal 0 1 :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => by positivity)
      ((intgGtReal2 4).const_mul _) (Filter.Eventually.of_forall fun z => by
        have := maxLePow_4 hA' (radius y * z)
        calc _ ≤ _ := this
          _ = _ := by ring)
  have four : ∫ z, z ^ 4 ∂gaussianReal 0 1 = 3 := by
    have := gsEqFac 2
    norm_num [Nat.doubleFactorial] at this
    exact this
  rw [integral_const_mul, four] at bound
  rw [dist_comm]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [sq]
  calc _ ≤ radius y ^ 4 / A ^ 2 * 3 := bound
    _ ≤ 4 * radius y ^ 4 / A ^ 2 := by
      have : 0 ≤ radius y ^ 4 := by positivity
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (2 * radius y ^ 2 / A) ^ 2 := by ring
/-- 分情形证明LinearIndependent。 -/
theorem linearIndependentUpdate {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι]
    [DecidableEq ι] {v : ι → V} (hvAux : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) :
    LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at hvAux ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k,
      u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k =
        i then (u i * c) • v j else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp [smul_add, mul_smul]
      · simp [hk]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum] at hg
  have hg' : ∑ k, ((g + Pi.single j (g i * c) : ι → K)) k • v k = 0 := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hg
  have hi := hvAux _ hg' i
  simp only [Pi.add_apply, Pi.single_apply, hij, ite_false, add_zero] at hi
  intro k
  have hk := hvAux _ hg' k
  by_cases hkj : k = j
  · subst hkj
    simpa [hi] using hk
  · simpa [Pi.single_apply, hkj] using hk
/-- 分情形证明OrthonormalCond。 -/
theorem updateRowAux {p : ℕ} [Fact p.Prime] {𝒜 σ : Type} [Fintype σ] [DecidableEq σ]
    {M : Matrix σ 𝒜 (WittField p)} (h : OrthonormalCond M) {α γ : σ} (hNeA : α ≠ γ) (χ : WittField p) :
    OrthonormalCond (M.updateRow α (M α + χ • M γ)) := by
  unfold OrthonormalCond at h ⊢
  have e : (fun a l => ((M.updateRow α (M α + χ • M γ)) a l).coeff 0) =
      Function.update (fun a l => (M a l).coeff 0) α
        ((fun l => (M α l).coeff 0) + χ.coeff 0 • fun l => (M γ l).coeff 0) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [Matrix.updateRow_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [Matrix.updateRow_apply, ha]
  rw [e]
  exact linearIndependentUpdate h hNeA _
/-- 逐点验证matrixAux_31恒等式。 -/
theorem topEqBot {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hs : SmLiftH top bot)
    (c : B → R) (w : σ → 𝒜 → R) (b : B) : matrixAux_31 top bot c w (bot b) = w (bot b) := by
  funext l
  simp [matrixAux_31, hs.2]
/-- 分情形证明matrixAux_31恒等式。 -/
theorem topEqUpdate {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] [DecidableEq B]
    {top bot : B → σ} (hs : SmLiftH top bot) (c : B → R) (w : σ → 𝒜 → R) {b : B} {s : Finset B}
    (hb : b ∉ s) :
    matrixAux_31 top bot (fun β => if β ∈ insert b s then c β else 0) w =
      Function.update (matrixAux_31 top bot (fun β => if β ∈ s then c β else 0) w) (top b)
        (matrixAux_31 top bot (fun β => if β ∈ s then c β else 0) w (top b) + c b • w (bot b)) := by
  funext α l
  by_cases hα : α = top b
  · subst hα
    simp [matrixAux_31, hs.1.eq_iff, hb]
  · rw [Function.update_of_ne hα]
    simp only [matrixAux_31]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · have : β ≠ b := fun e => hα (e ▸ hβ.symm)
      simp [hβ, this]
    · simp [hβ]
section EqSelfIffTrueSqrtEqZero
variable {A : SmMask} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 分情形证明sections恒等式。 -/
theorem unfoldSumCommEq (S : SubRead A n) (a b : σ × Fin n → ℝ) : sections S a b = sections S b a := by
  unfold sections
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have : cardEqT σ n S.κ y x = cardEqT σ n S.κ x y := by
    unfold cardEqT
    by_cases h : y.1 = x.1
    · simp [h, min_comm]
    · simp [h, Ne.symm h]
  rw [this]
  ring
/-- 整理多项式得差恒等式。 -/
theorem subEqAdd (S : SubRead A n) (a b : σ × Fin n → ℝ) :
    sections S (fun x => a x - b x) (fun x => a x - b x) = sections S a a + sections S b b - 2 * sections S a b := by
  have h : sections S (fun x => a x - b x) (fun x => a x - b x) =
      sections S a a - sections S a b - sections S b a + sections S b b := by
    simp only [sections, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, unfoldSumCommEq S b a]
  ring
end EqSelfIffTrueSqrtEqZero
/-- 用归纳法证明HeightTransferCond_8。 -/
theorem contMatrix : HeightTransferCond_8 := by
  intro A n S P 𝒜 σ _ _ _ _ w E hP hw hU
  have C := (S.cont P hP).matNeZero
  have hip : ∀ a b, cPair (S.mvPEqEval w a P E) (S.mvPEqEval w b P E) = sections S (fun x => (a x : ℝ)) fun x =>
      (b x : ℝ) :=
    fun a b => C.gram E _ a b hU hw
  have hn : ∀ a, radius (S.mvPEqEval w a P E) = valLtOne S a 0 := by
    intro a
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x
      simp
    rw [valLtOne, h0, ← hip, matEqPow, Real.sqrt_sq (valNN _)]
  have hnormal : ∀ a, PPM.SubEqCases (S.mvPEqEval w a P E) := fun a => C.normal E _ a hU hw
  refine ⟨fun a b => ⟨?_, hn a, valEqZero158 (hnormal a), hip a b⟩, ?_, ?_, ?_, ?_⟩
  · rw [valLtOne, subEqAdd, ← hip, ← hip, ← hip, matEqPow, matEqPow, ← intIoi, Real.sqrt_sq dist_nonneg]
  · intro a h hh
    rw [SubRead.mvPEqEval, C.zMod_5 E _ a h hU hw]
    congr 1
    funext α
    exact hh α
  · intro τ _ f a b hf hab hzeroA
    refine ⟨hw.comp f hf, ?_⟩
    have e := C.sub E _ ⟨f, hf⟩ a hU hw hzeroA
    rw [SubRead.mvPEqEval, SubRead.mvPEqEval, e]
    congr 1
    funext q
    exact hab q.1 q.2
  · intro B _ top bot c hs
    classical
    have key : ∀ s : Finset B, MatrixCond_2 P (matrixAux_31 top bot (fun β => if β ∈ s then c β else 0) w) ∧
        ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, subMemL (fun j => a (top β, j)) l ≤
            subMemL (fun j => a (bot β, j)) l) →
          S.mvPEqEval (matrixAux_31 top bot (fun β => if β ∈ s then c β else 0) w) a P E = S.mvPEqEval w a P E := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have e : matrixAux_31 top bot (fun β => if β ∈ (∅ : Finset B) then c β else 0) w = w := by
          funext α l
          simp [matrixAux_31]
        rw [e]
        exact ⟨hw, fun _ _ => rfl⟩
      | insert b s hb ih =>
        obtain ⟨frame, pts⟩ := ih
        set w₀ := matrixAux_31 top bot (fun β => if β ∈ s then c β else 0) w with hw₀
        have hNeA : top b ≠ bot b := hs.2 b b
        have mat : (Matrix.of fun α l =>
            P.2 (matrixAux_31 top bot (fun β => if β ∈ insert b s then c β else 0) w α l)) =
            (Matrix.of fun α l => P.2 (w₀ α l)).updateRow (top b)
              ((Matrix.of fun α l => P.2 (w₀ α l)) (top b) +
                (((P.1 : ℕ) : WittField P.1) ^ 0 * P.2 (c b)) • (Matrix.of fun α l => P.2 (w₀ α l))
                    (bot b)) := by
          rw [topEqUpdate hs c w hb]
          ext α l
          by_cases hα : α = top b
          · subst hα
            simp [Matrix.updateRow_apply, hw₀, topEqBot hs]
          · simp [Matrix.updateRow_apply, hα, hw₀]
        refine ⟨?_, fun a cond => ?_⟩
        · unfold MatrixCond_2
          rw [mat]
          exact updateRowAux frame hNeA _
        · rw [← pts a cond, SubRead.mvPEqEval, SubRead.mvPEqEval, mat]
          rcases cond b with h0 | hl
          · simp [h0]
          · exact C.mvPDvdEval E _ a (top b) (bot b) 0 _ hNeA hU frame fun m => by simpa using hl m
    have e : matrixAux_31 top bot (fun β => if β ∈ (Finset.univ : Finset B) then c β else 0) w =
        matrixAux_31 top bot c w := by
      simp
    rw [← e]
    exact key Finset.univ
  · intro a x hx
    rw [← hn a]
    exact distBound_41 (hnormal a) hx
end Arithmetic.AllDegreesForm.BigOperatorsLam.TypCond_2
end
end
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
export Arithmetic.AllDegreesForm.BigOperatorsLam.TypCond_2 (contMatrix)
end Arithmetic.AllDegreesForm.BigOperatorsLam
end

/- P.M56778 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_36
variable {p : ℕ} [Fact p.Prime]
/-- 由v'推出Function.Injective。 -/
theorem injGtMod {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective fun v => (N v : ZMod p)) :
    Function.Injective fun v => oneCl (N v : ZMod p) := by
  intro v v' h
  refine hN ?_
  have h' : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v') := Option.some_injective _ h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective h'
/-- 改写后证明距离的上界。 -/
theorem distBound_196 {W : ResGeo.ResGG p} {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective fun v => (N v : ZMod p)) (u z : Fin k → W.M.F)
    (s : OnePoint (ResGeo.PFC p)) :
    dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u s) (evalE7 p (fun v => oneCl (N v : ZMod p)) z s) ≤
      ∑ v, dist (u v) (z v) := by
  classical
  have hi := injGtMod hN
  refine (ResGeo.distBd8 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hi.injOn]
  simp only [hi.extend_apply]
/-- 改写后证明radius恒等式。 -/
theorem amEqSupp [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n}
    {ξ : SubmZModCarrier W n} {κ : ℝ}
    (hR : BaseSubmZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → MSS → ZMod (p ^ n)) {w w' : Matrix σ A (WittField p)} (a : σ × Fin n → ℝ≥0)
    (hZImpl : LocU (fun ω α => Z α ω))
    (hw : OrthonormalCond w) (hw' : OrthonormalCond w') : radius (ξ Z w a) = radius (ξ Z w' a) := by
  have h := hR.gram Z w a a hZImpl hw
  have h' := hR.gram Z w' a a hZImpl hw'
  rw [ZeroSpace.matEqPow] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (ZeroSpace.valNN _) (ZeroSpace.valNN _) two_ne_zero).1 h
end PrimeNeZeroCond_36
open PrimeNeZeroCond_36 in
/-- 由线性关系推出PrimeNeZeroCond_36。 -/
theorem topBot_12 : PrimeNeZeroCond_36 := by
  intro p _ _ W n ξ κ ζ hR hE A σ B _ _ _ _ _ Z w a top bot k N u s hZImpl hw hinj hI hN hs
  set z : WittField p → W.M.F := fun t => ξ Z (matrixAux_83 top bot t w) a
  set X := radius (ξ Z w a)
  have hX : 0 ≤ X := ZeroSpace.valNN _
  have hzs : radius (z s) = X :=
    amEqSupp hR Z a hZImpl (BigOperatorsLam.SubmTopCond.matrixTop hinj s hw) hw
  have hex := hE Z w a top bot k N s hZImpl hw hinj hI hN hs
  have hd := distBound_196 hN u (fun v => z (N v : WittField p)) (onePointSubfield_2 s)
  have hip := matLeDist (z s) (evalE7 p (fun v => oneCl (N v : ZMod p)) (fun v => z (N v : WittField p))
      (onePointSubfield_2 s))
    (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s))
  rw [matE (z s), matE (z s), hzs, dist_comm] at hip
  have hsum : ∑ v, X * (X - dist (u v) (z (N v : WittField p))) = k * X ^ 2 - X * ∑ v,
      dist (u v) (z (N v : WittField p)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
    ring
  change ∑ v, X * (X - dist (u v) (z (N v : WittField p))) - topBot_3 κ top bot a ≤ _
  rw [hsum]
  have := mul_le_mul_of_nonneg_left hd hX
  unfold topBot_3 at hex ⊢
  linarith
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_44
/-- 改写后证明cPair恒等式。 -/
theorem matrixEqPow_23 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ}
    {ζ : BotCases W n}
    {ξ : SubmZModCarrier W n} {κ : ℝ} (hR : BaseSubmZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A]
        [Fintype σ]
    [DecidableEq σ] {Z : A → MSS → ZMod (p ^ n)} (hZImpl : LocU (fun ω α => Z α ω))
    {w w' : Matrix σ A (WittField p)}
    (hw : OrthonormalCond w) (hw' : OrthonormalCond w') (a : σ × Fin n → ℝ≥0) :
    cPair (ξ Z w' a) (ξ Z w' a) = radius (ξ Z w a) ^ 2 := by
  rw [← matEqPow, hR.gram Z w' a a hZImpl hw', hR.gram Z w a a hZImpl hw]
/-- 由线性关系推出和式的上界。 -/
theorem sumLeMatrix_3 {p : ℕ} [Fact p.Prime] (W : ResGeo.ResGG p) {k : ℕ}
    {N : Fin k → OnePoint (ResGeo.PFC p)} (hN : Function.Injective N) (u : Fin k → W.M.F)
    (c : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M) (hc : c.MatEnd)
    (s : OnePoint (ResGeo.PFC p)) :
    ∑ v, c.intSubr (N v) (u v) - c.rHEqSupp ≤ cPair (evalE7 p N u s) (c.rHBd s) := by
  classical
  have hle := (ResGeo.sm52 p (Finset.univ.image N) (Function.extend N u 0)).le c hc
  rw [BinFm.monEnd.TotalTop, Finset.sum_image hN.injOn] at hle
  simp only [hN.extend_apply] at hle
  have hSLeUniv := BinFm.monEnd.matBd5 c (ResGeo.sm34 p (Finset.univ.image N) (Function.extend N u 0)) s
  rw [ResGeo.smId2] at hSLeUniv
  unfold evalE7
  rw [matE]
  linarith
end PrimeNeZeroCond_44
open PrimeNeZeroCond_44 in
/-- 由线性关系推出PrimeNeZeroCond_44。 -/
theorem topBot_16 : PrimeNeZeroCond_44 := by
  intro p _ _ W n ξ κ ζ hR hW A σ B _ _ _ _ _ Z w a top bot k N s hZImpl hw hinj hI hN hs
  obtain ⟨c, hc⟩ := hW Z w a top bot k N s hZImpl hw hinj hI hN hs
  have hK : Function.Injective (fun v => oneCl (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  have key := sumLeMatrix_3 W hK (fun v => ξ Z (matrixAux_83 top bot (N v : WittField p) w) a) c hc.fin
      (onePointSubfield_2 s)
  rw [hc.fib] at key
  have hdegAux := hc.deg
  simp only [matrixEqPow_23 hR hZImpl hw (BigOperatorsLam.SubmTopCond.matrixTop hinj _ hw), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hdegAux
  linarith
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_51
/-- 由定义得Function.Injective。 -/
theorem injectiveGt_8 {σ : Type} {α γ : σ} (h : α ≠ γ) :
    Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
  rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hxy
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl
section ValuationFilterCond
variable {p : ℕ} [Fact p.Prime] {A σ B : Type} [DecidableEq σ] [Fintype B] {top bot : B → σ}
/-- 改写后证明和式恒等式。 -/
theorem topEq_62 {R : Type} [AddCommMonoid R] (hinj : Function.Injective (Sum.elim top bot))
    (β : B) (f : B → R) :
    (∑ β', if top β' = top β then f β' else 0) = f β := by
  rw [Finset.sum_eq_single β]
  · simp
  · intro β' _ hNeA
    have h : top β' ≠ top β := fun h => hNeA (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
    simp [h]
  · simp
/-- 逐点验证matrixAux_83恒等式。 -/
theorem matrixEqTop_2 (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t : WittField p)
    (w : Matrix σ A (WittField p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    matrixAux_83 top bot t w α = matrixAux_163 (top β) (bot β) t w α := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [matrixAux_83, matrixAux_163, topEq_62 hinj β]
    simp
  · simp [matrixAux_83, matrixAux_163, hsep]
/-- 逐点验证差恒等式。 -/
theorem topEq_22 (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t' u : WittField p)
    (w : Matrix σ A (WittField p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    matrixAux_163 (top β) (bot β) (t' - u) (matrixAux_83 top bot u w) α =
        matrixAux_163 (top β) (bot β) t' w α := by
  have hsep : ∀ β β', top β' ≠ bot β := fun β β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [matrixAux_83, matrixAux_163, topEq_62 hinj β]
    simp [hsep]
    ring
  · simp [matrixAux_83, matrixAux_163, hsep]
end ValuationFilterCond
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n}
  {ξ : SubmZModCarrier W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] {Z : A → MSS → ZMod (p ^ n)}
/-- 逐点验证M'恒等式。 -/
theorem rangeEmbeddingEq (hr : BaseSubmZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (S : σ → Prop)
    [DecidablePred S]
    {M M' : Matrix σ A (WittField p)} (hM : OrthonormalCond M) (hM' : OrthonormalCond M') (hMM' : ∀ α, S α → M α = M' α)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ x, ¬ S x.1 → a x = 0) : ξ Z M a = ξ Z M' a := by
  have hs : ∀ q : σ × Fin n, q.1 ∉ Set.range (Function.Embedding.subtype S) → a q = 0 := fun q hq =>
    ha q fun h => hq ⟨⟨q.1, h⟩, rfl⟩
  rw [hr.sub Z M (Function.Embedding.subtype S) a hZImpl hM hs,
      hr.sub Z M' (Function.Embedding.subtype S) a hZImpl hM' hs]
  congr 1
  funext i l
  exact congrFun (hMM' i.1 i.2) l
end PrimeNeZeroCond_51
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end
end

/- P.M33004 -/
/- 把素数幂层的滤过规则扩充到维特向量。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFact_2
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {dep : ι → ℕ}
/-- 逐点定义matrixFinrankEq。 -/
def matrixFinrankEq (ξ : SubmZModCarrier W n) (E : G.mat2 dep → MSS → ZMod (p ^ n)) (y : ι → WittField p)
    (T : Finset (WCP.inrE dep)) : W.M.F :=
  ξ E (Matrix.of (G.rkE dep y fun α => Pi.single α 1)) (G.wt dep (eval3 T) 0)
end Arithmetic.AllDegreesForm.DyadSample.DepFact_2
end
end

/- P.M55909 -/
/- 把素数幂层的滤过规则扩充到维特向量。 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFact_2
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm RMA
/-- 要求所需的c存在。 -/
def PrimeSubfieldCond_29 : Prop := ∀ (p : ℕ) [Fact p.Prime] {m : ℕ} {Ω M : FMS.{0} (ResGeo.PFC p)} {κ : ℝ}
  (X : SFModules m Ω κ) {Φ : Ω.toSMS.Hom M.toSMS} (h : FMS.SubAppH Φ), p ≠ 2 →
    ∃ c : ℝ, ∀ᶠ D in atTop, ∃ u : PrStab (n := m + 1) (fun z => (X.finsuppEqAdd z).map h) D c,
      ∀ ξ, u.U ξ = ofFnUnits (fun z => (X.finsuppEqAdd z).map h) D ξ
/-- 要求所需的w存在。 -/
def PrimeNeZeroCond_77 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n)
  (κ : ℝ) {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → MSS → ZMod (p ^ n)) (d : CardSubMemH ζ κ j E)
  (D c : ℕ) (u : ∀ β, PrStab (d.prod5 β) D c),
    ∃ w : SACell d.midMem D (Fintype.card σ * c), ∀ ξ, (w.U ξ).1 = univList fun β => ((u β).U (ξ β)).1
/-- 要求OrthonormalCond。 -/
def PrimeDepCond_16 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (y : ι → WittField p), OrthonormalCond (Matrix.of (G.rkE dep y fun α : G.mat2 dep => Pi.single α (1 : WittField p)))
/-- 要求matrixFinrankEq恒等式。 -/
def PrimeNeZeroCond_78 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n)
  (ξ : SubmZModCarrier W n) (κ : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (E : G.mat2 dep → MSS → ZMod (p ^ n))
  (y : ι → WittField p) (hj : ∀ β : WCP.inrE dep, β.1.2 < n), BaseSubmZModBotData ζ ξ κ → LocU (fun ω α => E α ω) →
    OrthonormalCond (Matrix.of (G.rkE dep y fun α : G.mat2 dep => Pi.single α (1 : WittField p))) →
    matrixFinrankEq ξ E y ∅ = 0 ∧ ∀ (β : WCP.inrE dep) (T : Finset (WCP.inrE dep)), β ∉ T →
      matrixFinrankEq ξ E y (insert β T) =
        (APF.RMA.box (ξ E (matrixAux_177 β (y β.1.1)) (Pi.single ((), ⟨β.1.2, hj β⟩) 1)) (matrixFinrankEq ξ E y T))
/-- 要求LocSm2。 -/
def PrimeNeZeroCond_79 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n) (κ : ℝ)
  {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → MSS → ZMod (p ^ n)) (d : CardSubMemH ζ κ j E) (D : ℕ)
  (c : ℝ) (u : ∀ β, PrStab (d.prod5 β) D c) (ξ : WCP.Pt p σ (midCl p)) (t : σ → W.M.F) (cone : Finset σ → W.M.F)
  (ε : ℝ), cone ∅ = 0 → (∀ β T, β ∉ T → cone (insert β T) = (APF.RMA.box (t β) (cone T))) →
    (∀ β, LocSm2 ((u β).U (ξ β)).1 (d.prod5 β 0).up (t β) ε) →
    ∀ T, LocSm2 (univList fun β => ((u β).U (ξ β)).1) (fractionSr ζ j E 0 (eval3 T) 0) (cone T) (T.card * ε)
/-- 要求PrimeNeZeroCond_57。 -/
def ArithAllDegreesFormCond_84 : Prop :=
  PrimeSubfieldCond_29 → PrimeNeZeroCond_77 → PrimeDepCond_16 → PrimeNeZeroCond_78 → PrimeNeZeroCond_79 → PrimeNeZeroCond_57
end Arithmetic.AllDegreesForm.DyadSample.DepFact_2
end
end

/- P.M06977 -/
/- 把素数幂层的滤过规则扩充到维特向量。 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFact_2
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm RMA
open FMS SMS APF.ResGeo
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → MSS → ZMod (p ^ n)}
omit [Fintype σ] in
/-- 分情形证明eval3恒等式。 -/
private theorem insertEqSingle {β : σ} {T : Finset σ} (h : β ∉ T) : eval3 (insert β T) = Pi.single β 1 + eval3 T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [eval3, e, h]
  · simp [eval3, e]
/-- 改写后证明fractionSr恒等式。 -/
private theorem insertShift (d : CardSubMemH ζ κ j E) (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    fractionSr ζ j E z (eval3 (insert β T)) 0 = (APF.RMA.box ((d.prod5 β (z β)).up) (fractionSr ζ j E z (eval3 T) 0)) := by
  rw [← d.singleEqProd2, ← d.add143, insertEqSingle h, add_zero]
/-- 用归纳法证明fractionSr恒等式。 -/
private theorem indOnEmptyEq2 (d : CardSubMemH ζ κ j E) {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    fractionSr ζ j E z (eval3 T) 0 = fractionSr ζ j E z' (eval3 T) 0 := by
  induction T using Finset.induction_on with
  | empty => exact (d.evalEqU z fun _ => le_rfl).trans (d.evalEqU z' fun _ => le_rfl).symm
  | insert β T hβ ih =>
    rw [insertShift d z hβ, insertShift d z' hβ, h β (Finset.mem_insert_self β T),
      ih fun β' hβ' => h β' (Finset.mem_insert_of_mem hβ')]
/-- 由d.prod15推出d.prod5等条件同时成立。 -/
private theorem prodEq_115 (d : CardSubMemH ζ κ j E) (β β' : σ) (h : β ≠ β') (w w') :
    (d.prod5 β w).DifferentiableIcc (d.prod5 β' w').up ∧ (d.prod5 β w).DifferentiableIcc (d.prod5 β' w').degEv := d.prod15 h w w'
section Product
variable {d : CardSubMemH ζ κ j E} {D : ℕ} {c : ℝ} (u : ∀ β, PrStab (d.prod5 β) D c)
/-- 逐点定义overAux_22。 -/
private def overAux_22 (ξ : WCP.Pt p σ (midCl p)) : (mvMat W.M)ˣ :=
  valInvMulE (prodEq_115 d) (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)
/-- 由定义得overAux_22恒等式。 -/
private theorem overEq_7 (ξ : WCP.Pt p σ (midCl p)) :
    (overAux_22 u ξ).1 = univList fun β => ((u β).U (ξ β)).1 := rfl
/-- 由定义得overAux_22恒等式。 -/
private theorem overEq_9 (ξ : WCP.Pt p σ (midCl p)) :
    (overAux_22 u ξ)⁻¹.1 = univList fun β => ((u β).U (ξ β))⁻¹.1 := rfl
/-- 用外延性验证overAux_22为一。 -/
private theorem overEqOne_2 : overAux_22 u 0 = 1 :=
  Units.ext (by simp only [overEq_7, Pi.zero_apply, PrStab.U_zero]; exact one48)
/-- 改写后证明SAEndSupp。 -/
private theorem cellOverGt {f : σ → WittVector p (midCl p) → mvMat W.M} {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → mvMat W.M}
    (hf : ∀ β ξ, Over (d.prod5 β) (f β ξ)) (grA : ∀ β, IsLocalIdeal (d.prod5 β 0) D (f β) (co β)) :
    d.midMem.SAEndSupp D fun ξ => univList fun β => f β (ξ β) := fun k k' => by
  have cell := d.midMem.max11 d.cellIff2.hCellEqProd d.cellIff2.hCellEqProd2 D
  have pr : ∀ (k : σ → ℤ) β, Over (d.prod5 β) ((d.prod5 β 0).degMinpoly p D (k β)) := fun _ _ => .instMulIdCard 0 _
  obtain ⟨x, wt, val⟩ := prodMemSMon (fun β => (grA β).mulMemSMon (k' β) (k β)) Finset.univ.toList
  refine ⟨x, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [wt I hI, Finset.sum_map_toList, Finset.univ_sum_single]
  · rw [cell, cell, mul210 (prodEq_115 d) (pr k') fun β => hf β _,
      mul210 (prodEq_115 d) (fun β => (pr k' β).mul (hf β _)) (pr k)]
    exact val ξ
/-- 由stabProd推出Stab。 -/
private theorem stabOver_2 {S : W.M.Sub Unit} (h : ∀ β w, (d.prod5 β w).MsSetCell S)
    (ξ : WCP.Pt p σ (midCl p)) : Stab (overAux_22 u ξ).1 S :=
  stabProd (fun β => (u β).stab10 _ (h β)) _
/-- 由commute16推出Commute。 -/
private theorem commuteOver_2 (ξ : WCP.Pt p σ (midCl p)) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    Commute (overAux_22 u ξ).1 (d.midMem.e (morGt ⁻¹' F)) :=
  d.midMem.commute16 (msMorGt hF) (stabOver_2 u (fun β w => d.prodCell β w hF) ξ)
    (stabOver_2 u (fun β w => d.prodCell β w hF.compl) ξ)
/-- 改写后证明d.C.cell恒等式。 -/
private theorem cellEq_17 (ξ : WCP.Pt p σ (midCl p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).sub3 (overAux_22 u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  rw [d.cellIff2.hCellEqStep, ← d.single38 0]
  exact aEqB4 (stabOver_2 u (fun β' w => d.lam4 β' w 0 rfl a) ξ) (appEnd _ _).ge
variable (hc : 0 ≤ c)
include hc
/-- 分情形证明LocSm2。 -/
private theorem overCard_2 (ξ ε : WCP.Pt p σ (midCl p)) (β : σ) :
    LocSm2 ((overAux_22 u ε)⁻¹ * (overAux_22 u ξ)⁻¹ * overAux_22 u (ξ + ε)).1 (d.prod5 β 0).up (d.prod5 β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have inv : ∀ (ξ : WCP.Pt p σ (midCl p)) β, Over (d.prod5 β) ((u β).U (ξ β))⁻¹.1 :=
    fun ξ β => ((u β).over _).fderivE
  rw [Units.val_mul, Units.val_mul, overEq_9, overEq_9, overEq_7,
    mul210 (prodEq_115 d) (inv ε) (inv ξ),
    mul210 (prodEq_115 d) (fun β => (inv ε β).mul (inv ξ β)) fun β => (u β).over _, ← Finset.card_univ,
    ← Finset.length_toList]
  refine prodA3 (fun β' => ?_) _
  by_cases h : β' = β
  · subst h
    exact (sgSubIff.1 ((u β').castGtNe (ξ β') (ε β'))).1
  · have comapBd := fun a w => (d.prod15 h w 0).1 a
    refine (LocSm2.subZeroSubmSys fun a => ?_).mono (by positivity)
    exact (((u β').stab3 _ (comapBd a)).mul ((u β').stab3 _ (comapBd a))).mul ((u β').stab10 _ (comapBd a))
/-- 分情形证明LocSm2。 -/
private theorem offEqRight {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0) (off : ∀ β', β' ≠ β → z' β' = z β')
    (T : Finset σ) : LocSm2 ((u β).U (z' β)).1 (fractionSr ζ j E z (eval3 T) 0) (fractionSr ζ j E z' (eval3 T) 0) (c / (p : ℝ) ^ D) := by
  have sumSm2 : ∀ T : Finset σ, β ∉ T → LocSm2 ((u β).U (z' β)).1 (fractionSr ζ j E z (eval3 T) 0) (fractionSr ζ j E z' (eval3 T) 0) 0 :=
    fun T hT => by
    rw [indOnEmptyEq2 d (z := z') (z' := z) fun β' hβ' => off β' fun e => hT (e ▸ hβ')]
    exact .subZeroSubmSys fun a => (u β).stab10 _ fun w => d.lam4 β w z (ite_eq_right hT) a
  by_cases hβ : β ∈ T
  · rw [← Finset.insert_erase hβ, insertShift d z (T.notMem_erase β), insertShift d z' (T.notMem_erase β), h₀,
      Int.cast_zero]
    simpa only [add_zero] using (sgSubIff.1 ((u β).pt (z' β))).1.box (sumSm2 _ (T.notMem_erase β))
  · exact (sumSm2 T hβ).mono (by positivity)
/-- 用归纳法证明LocSm2。 -/
private theorem prodGt25 (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    LocSm2 (l.map fun β => ((u β).U (z β)).1).prod (fractionSr ζ j E 0 (eval3 T) 0)
      (fractionSr ζ j E (fun β => if β ∈ l then z β else 0) (eval3 T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil => simpa [Pi.zero_def] using LocSm2.subZeroSubmSys fun a => Stab.ackMem ((fractionSr ζ j E 0 (eval3 T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have step := offEqRight u hc (z := fun β => if β ∈ l then z β else 0)
      (z' := fun β' => if β' ∈ β :: l then z β' else 0) (ite_eq_right hβ) (fun β' h => by simp [h]) T
    rw [ite_eq_left List.mem_cons_self] at step
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (step.mul (ih hl)).mono (add_comm _ _).le
/-- 化简后证明LocSm2。 -/
private theorem overCard (z : σ → ℤ) (T : Finset σ) :
    LocSm2 (overAux_22 u (WCP.wittVec2 p (midCl p) z)).1 (fractionSr ζ j E 0 (eval3 T) 0)
      (fractionSr ζ j E z (eval3 T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have all := prodGt25 u hc z T Finset.univ.nodup_toList
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, Finset.length_toList, Finset.card_univ] at all
  exact all
end Product
/-- 改写后证明PrimeNeZeroCond_77。 -/
theorem castNonnegConst : PrimeNeZeroCond_77 := by
  intro p _ _ W n ζ κ σ _ _ j E d D c u
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have const : ((Fintype.card σ * c : ℕ) : ℝ) / (p : ℝ) ^ D = Fintype.card σ * ((c : ℝ) / (p : ℝ) ^ D) := by
    rw [Nat.cast_mul, mul_div_assoc]
  refine ⟨{ U := overAux_22 u
            zero := overEqOne_2 u
            poly := cellOverGt (fun β => (u β).over) fun β => (u β).smE
            hGt_5 := cellOverGt (fun β ξ => ((u β).over ξ).fderivE) fun β => (u β).hGt_6
            measurableSetCommute := fun ξ _ => commuteOver_2 u ξ
            hCell3 := cellEq_17 u
            castGtNe := fun ξ ε β a => ?_
            pt := fun z T a => const ▸ overCard u hc z T a }, fun ξ => overEq_7 u ξ⟩
  rw [const]
  exact (congrArg _ (d.cellIff2.hCellEqProd β a)).trans_le
    ((overCard_2 u hc ξ ε β a).trans_eq (d.cellIff2.hCellEqProd β _).symm)
end Arithmetic.AllDegreesForm.DyadSample.DepFact_2
end
end

/- P.M04718 -/
/- 把素数幂层的滤过规则扩充到维特向量。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFact_2
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm RMA
namespace PrimeNeZeroCond_79
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → MSS → ZMod (p ^ n)}
omit [Fintype σ] in
/-- 分情形证明eval3恒等式。 -/
theorem insertEqSingle {β : σ} {T : Finset σ} (h : β ∉ T) : eval3 (insert β T) = Pi.single β 1 + eval3 T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [eval3, e, h]
  · simp [eval3, e]
omit [Fintype σ] in
/-- 用外延性验证eval3为零。 -/
theorem aevalEqEqZero_18 : eval3 (∅ : Finset σ) = 0 := by
  ext β : 1
  simp [eval3]
/-- 逐点验证fractionSr为零。 -/
theorem valueEqZero_1065 (d : CardSubMemH ζ κ j E) : fractionSr ζ j E 0 0 0 = 0 := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  have h := zeta.smul (smZMod57 0 E) 0 (smZMod56 n j 0 0) (d.smModGt8 0)
  have w : smZMod56 n j (0 : σ → ℝ≥0) 0 = 0 := funext fun q => by simp [smZMod56]
  simp only [zero_smul, RMA.valEqZero3] at h
  change ζ (smZMod57 0 E) (smZMod56 n j 0 0) = 0
  rw [w]
  exact h
/-- 改写后证明fractionSr恒等式。 -/
theorem insert4 (d : CardSubMemH ζ κ j E) {β : σ} {T : Finset σ} (h : β ∉ T) :
    fractionSr ζ j E 0 (eval3 (insert β T)) 0 = (APF.RMA.box ((d.prod5 β 0).up) (fractionSr ζ j E 0 (eval3 T) 0)) := by
  have single := d.singleEqProd2 0 β
  simp only [Pi.zero_apply, Int.cast_zero] at single
  rw [← single, ← d.add143, insertEqSingle h, add_zero]
/-- 改写后证明LocSm2。 -/
theorem subZeroLeTop {K : Type} [Field K] {M : FMS.{0} K} (φ : mvMat M) : LocSm2 φ 0 0 0 := fun a => by
  rw [sub_zero, L2F.stepEqBot]
  split_ifs
  · exact le_top
  · exact (SMS.Sub.subEqBot5 φ).le
/-- 改写后证明LocSm2。 -/
theorem commuteEqOrNeGt (d : CardSubMemH ζ κ j E) {D : ℕ} {c : ℝ} (u : ∀ β, PrStab (d.prod5 β) D c)
    (ξ : WCP.Pt p σ (midCl p)) (β : σ) {y : W.M.F} {ε : ℝ}
    (h : LocSm2 ((u β).U (ξ β)).1 (d.prod5 β 0).up y ε) :
    LocSm2 (univList fun β => ((u β).U (ξ β)).1) (d.prod5 β 0).up y ε := by
  set f : σ → mvMat W.M := fun β => ((u β).U (ξ β)).1
  have mvPNeEval : ∀ a b, Commute (f a) (f b) := fun a b => by
    rcases eq_or_ne a b with rfl | ne
    · exact Commute.refl _
    · exact ((u a).over (ξ a)).commute6 (d.prod15 ne) ((u b).over (ξ b))
  have mem : β ∈ (Finset.univ : Finset σ).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  have nd := Finset.nodup_toList (Finset.univ : Finset σ)
  have split : univList f = f β * ((Finset.univ.toList.erase β).map f).prod := by
    rw [univList, ← List.prod_cons, ← List.map_cons]
    exact ((List.perm_cons_erase mem).map f).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun a b => mvPNeEval a b))
  have adjLeSm : ∀ a, ResGeo.Stab ((Finset.univ.toList.erase β).map f).prod ((d.prod5 β 0).up.step a) := fun a =>
    List.prod_induction (fun φ => ResGeo.Stab φ _) (fun _ _ h h' => h.mul h') (ResGeo.Stab.ackMem _) fun x hx => by
      obtain ⟨β', hβ', rfl⟩ := List.mem_map.1 hx
      have ne : β' ≠ β := (nd.mem_erase_iff.1 hβ').1
      exact (u β').stab10 (ξ β') fun z => (d.prod15 ne z 0).1 a
  rw [split]
  simpa using h.mul (LocSm2.subZeroSubmSys adjLeSm)
end PrimeNeZeroCond_79
open PrimeNeZeroCond_79 in
/-- 用归纳法证明PrimeNeZeroCond_79。 -/
theorem coneShift : PrimeNeZeroCond_79 := by
  intro p _ _ W n ζ κ σ _ _ j E d D c u ξ t cone ε coneShift_2 coneShift_3 shift T
  induction T using Finset.induction_on with
  | empty =>
    rw [aevalEqEqZero_18, valueEqZero_1065 d, coneShift_2, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact subZeroLeTop _
  | insert β T hβ ih =>
    rw [insert4 d hβ, coneShift_3 β T hβ, Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul]
    exact ((commuteEqOrNeGt d u ξ β (shift β)).box ih).mono (add_comm _ _).le
end Arithmetic.AllDegreesForm.DyadSample.DepFact_2
end
end

/- P.M36519 -/
/- 把素数幂层的滤过规则扩充到维特向量。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFact_2
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm RMA
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
/-- 按条件分段定义matrixDep_17。 -/
private def matrixDep_17 (n : ℕ) (β : WCP.inrE dep) : G.mat2 dep × Fin n → ℝ≥0 := fun q =>
  if q.1 = (β, false) ∧ (q.2 : ℕ) = β.1.2 then 1 else 0
/-- 逐点验证G.wt为零。 -/
private theorem depAux_108 (n : ℕ) :
    G.wt dep (n := n) (eval3 (∅ : Finset (WCP.inrE dep))) 0 = 0 := by
  funext q
  simp [G.wt, eval3]
/-- 分情形证明G.wt恒等式。 -/
private theorem depAux_101 (n : ℕ) {β : WCP.inrE dep} {T : Finset (WCP.inrE dep)}
    (hβ : β ∉ T) : G.wt dep (n := n) (eval3 (insert β T)) 0 = matrixDep_17 n β + G.wt dep (eval3 T) 0 := by
  funext q
  rcases q with ⟨⟨γ, b⟩, k⟩
  by_cases hγ : γ = β
  · subst hγ
    cases b <;> simp [G.wt, eval3, matrixDep_17, hβ, G.InrD.matDep]
  · cases b <;> simp [G.wt, eval3, matrixDep_17, hγ, G.InrD.matDep]
/-- 分情形证明Matrix.of恒等式。 -/
private theorem matrixEq_1202 {p : ℕ} [Fact p.Prime] (y : ι → WittField p) (β : WCP.inrE dep) :
    (Matrix.of (G.rkE dep y fun α : G.mat2 dep => Pi.single α (1 : WittField p))).submatrix
      (fun _ : Unit => (β, false)) id = matrixAux_177 β (y β.1.1) := by
  ext _ x
  rcases x with ⟨γ, b⟩
  by_cases hγ : γ = β
  · subst hγ
    cases b <;> simp [G.rkE, matrixAux_177, G.InrD.submatId]
  · cases b <;> simp [G.rkE, matrixAux_177, G.InrD.submatId, hγ]
/-- 逐点验证Unit恒等式。 -/
private theorem matrixDepEqSingle (n : ℕ) (β : WCP.inrE dep) (hβ : β.1.2 < n) :
    (fun q : Unit × Fin n => matrixDep_17 n β ((β, false), q.2)) = Pi.single ((), ⟨β.1.2, hβ⟩) 1 := by
  funext ⟨⟨⟩, k⟩
  simp [matrixDep_17, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]
/-- 逐步推得PrimeNeZeroCond_78。 -/
theorem depCone : PrimeNeZeroCond_78 := by
  intro p _ _ W n ζ ξ κ ι _ _ dep E y hj matNeZero hE hw
  have cone : ∀ T, matrixFinrankEq ξ E y T =
      ξ E (Matrix.of (G.rkE dep y fun α : G.mat2 dep => Pi.single α (1 : WittField p))) (G.wt dep (eval3 T) 0) := fun _ => rfl
  refine ⟨?_, fun β T hβ => ?_⟩
  · rw [cone, depAux_108]
    calc _ = ξ E _ ((0 : ℝ≥0) • (0 : G.mat2 dep × Fin n → ℝ≥0)) := by rw [zero_smul]
      _ = 0 := by rw [matNeZero.smul E _ 0 0 hE hw, RMA.valEqZero3]
  · rw [cone, cone, depAux_101 n hβ, matNeZero.add E _ _ _ hE hw]
    congr 1
    let i : Unit ↪ G.mat2 dep := ⟨fun _ => (β, false), fun _ _ _ => rfl⟩
    rw [matNeZero.sub E _ i _ hE hw]
    · rw [← matrixEq_1202 y β, ← matrixDepEqSingle n β (hj β)]
      rfl
    · rintro ⟨γ, k⟩ hγ
      rw [matrixDep_17]
      split_ifs with h
      · exact absurd ⟨(), h.1.symm⟩ hγ
      · rfl
end Arithmetic.AllDegreesForm.DyadSample.DepFact_2
end
end

/- P.M63359 -/
/- 把素数幂层的滤过规则扩充到维特向量。 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFact_2
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm RMA
/-- 沿滤子验证该结论。 -/
theorem depElimInr_2 : ArithAllDegreesFormCond_84 := by
  intro depAux_137 submZMod_29 hClosedBallCons hRootAux_3 submZModDep p _ _ W n ζ ξ κ l ι _ _ dep E s hp hDepPos_3 hC hE
  have hj : ∀ β : WCP.inrE dep, fIff dep β < n := fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1)
  obtain ⟨b, hb⟩ := hC.action (fIff dep) hj E hE
  let d : CardSubMemH ζ κ (fIff dep) E := ⟨hC.exact, hj, hE, b⟩
  choose c₁ hc₁ using fun β : WCP.inrE dep => depAux_137 p (b.X β) (b.logAbs β) hp
  let domDeg : (ι → WittField p) → ι → WittField p := fun y i => (WittVector.frobenius)^[dep i - 1] (y i)
  choose c₂ hc₂ using fun q : WCP.inrE dep × s => hb q.1 (domDeg q.2.1 q.1.1.1)
  obtain ⟨C, sizes6⟩ := (Set.finite_range (Sum.elim c₁ c₂)).bddAbove
  have hK₁ : ∀ β, c₁ β ≤ ⌈C⌉₊ := fun β => (sizes6 ⟨Sum.inl β, rfl⟩).trans (Nat.le_ceil C)
  have hK₂ : ∀ q, c₂ q ≤ ⌈C⌉₊ := fun q => (sizes6 ⟨Sum.inr q, rfl⟩).trans (Nat.le_ceil C)
  refine ⟨d, Fintype.card (WCP.inrE dep) * ⌈C⌉₊, ?_⟩
  filter_upwards [eventually_all.2 hc₁, eventually_all.2 hc₂] with D hPowBd73 hPowBd75
  choose u hu using hPowBd73
  let u' : ∀ β, PrStab (d.prod5 β) D (⌈C⌉₊ : ℕ) := fun β => (u β).mono (hK₁ β)
  obtain ⟨w, hw⟩ := submZMod_29 p W n ζ κ (fIff dep) E d D ⌈C⌉₊ u'
  refine ⟨w, fun y hy x hx T a => ?_⟩
  have hsplit := hRootAux_3 p W n ζ ξ κ dep E (domDeg y) hj hC.matNeZero hE (hClosedBallCons p dep (domDeg y))
  have hpD : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have ht : ∀ β, LocSm2 ((u' β).U (x β)).1 (d.prod5 β 0).up
      (ξ E (matrixAux_177 β (domDeg y β.1.1)) (Pi.single ((), ⟨β.1.2, hj β⟩) 1)) ((⌈C⌉₊ : ℕ) / (p : ℝ) ^ D) := by
    intro β
    have hn := (sgSubIff.1 (hPowBd75 ⟨β, y, hy⟩ (x β) (hx β))).1
    rw [← hu β (x β)] at hn
    exact hn.mono (div_le_div_of_nonneg_right (hK₂ _) hpD.le)
  have algMap147 := submZModDep p W n ζ κ (fIff dep) E d D _ u' x _ (matrixFinrankEq ξ E (domDeg y)) _ hsplit.1 hsplit.2 ht T
  have hcard : (T.card : ℝ) * ((⌈C⌉₊ : ℕ) / (p : ℝ) ^ D) ≤
      ((Fintype.card (WCP.inrE dep) * ⌈C⌉₊ : ℕ) : ℝ) / (p : ℝ) ^ D := by
    rw [Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ T)) (by positivity)
  have key := algMap147.mono hcard a
  rw [hw x]
  simp only [subAux_29, mul_one]
  exact key
end Arithmetic.AllDegreesForm.DyadSample.DepFact_2
end
end

/- P.M16313 -/
/- 把素数幂层的滤过规则扩充到维特向量。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFact_2
open APF APF.PPM Arithmetic.AllDegreesForm
namespace PrimeDepCond_16
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
/-- 改写后证明系数恒等式。 -/
theorem singleMatrix_3 [DecidableEq ι] (a l : G.mat2 dep) :
    ((Pi.single a (1 : WittField p) : G.mat2 dep → WittField p) l).coeff 0 = (Pi.single a (1 : ResGeo.PFC p) : G.mat2 dep → _) l := by
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp [WittVector.one_coeff_zero, WittVector.zero_coeff]
/-- 按条件分段定义mvPDvdEval。 -/
def mvPDvdEval (c : ι → ResGeo.PFC p) : (G.mat2 dep → ResGeo.PFC p) →ₗ[ResGeo.PFC p] (G.mat2 dep → ResGeo.PFC p) where
  toFun x α := x α + if α.2 then c α.1.submatId * x (α.1, false) else 0
  map_add' x x' := by
    funext α
    rcases α with ⟨β, _ | _⟩ <;> simp; ring
  map_smul' a x := by
    funext α
    rcases α with ⟨β, _ | _⟩ <;> simp; ring
/-- 逐点验证LinearMap.ker恒等式。 -/
theorem linearMapKer_8 (c : ι → ResGeo.PFC p) : LinearMap.ker (mvPDvdEval (dep := dep) c) = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr fun x h => ?_
  have hf : ∀ β, x (β, false) = 0 := fun β => by simpa [mvPDvdEval] using congrFun h (β, false)
  funext ⟨β, b⟩
  cases b
  · exact hf β
  · simpa [mvPDvdEval, hf] using congrFun h (β, true)
end PrimeDepCond_16
open PrimeDepCond_16 in
/-- 逐点验证PrimeDepCond_16。 -/
theorem depKey_2 : PrimeDepCond_16 := by
  intro p _ ι _ _ dep y
  have key : (fun α l => (Matrix.of (G.rkE dep y fun α : G.mat2 dep => Pi.single α (1 : WittField p)) α l).coeff 0) =
      mvPDvdEval (dep := dep) (fun i => (y i).coeff 0) ∘ Pi.basisFun (ResGeo.PFC p) (G.mat2 dep) := by
    funext α l
    rcases α with ⟨β, _ | _⟩ <;>
      simp only [Matrix.of_apply, G.rkE, Pi.add_apply, Pi.smul_apply, smul_eq_mul, WittVector.add_coeff_zero,
        WittVector.mul_coeff_zero, singleMatrix_3] <;>
      rcases l with ⟨γ, _ | _⟩ <;> simp [mvPDvdEval, Pi.single_apply] <;> split_ifs <;> simp_all
  have h := (Pi.basisFun (ResGeo.PFC p) (G.mat2 dep)).linearIndependent.map'
    (mvPDvdEval (dep := dep) fun i => (y i).coeff 0) (linearMapKer_8 _)
  rw [← key] at h
  exact h
end Arithmetic.AllDegreesForm.DyadSample.DepFact_2
end
end

/- P.M09936 -/
/- 把素数幂层的滤过规则扩充到维特向量。 -/
section
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFact_2
open APF APF.PPM APF.ResGeo RMA
variable {p : ℕ} [Fact p.Prime] {Ω M : FMS.{0} (PFC p)}
/-- 由定义得所需的u存在。 -/
private theorem existsHomogUnits {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → MatMod Ω) (hL : ∀ z, (L z).degEv = (L 0).degEv)
    {Φ : Ω.toSMS.Hom M.toSMS} (h : FMS.SubAppH Φ)
    (castGtNe : ∀ ξ ε, SuccH (sgSub ((ofFnUnits L D ε)⁻¹ * (ofFnUnits L D ξ)⁻¹ * ofFnUnits L D (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, SuccH (sgSub (ofFnUnits L D z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)) :
    ∃ u : PrStab (fun z => (L z).map h) D c, ∀ ξ, u.U ξ = ofFnUnits (fun z => (L z).map h) D ξ := by
  obtain ⟨co, optionEquivLeftCoeff, g, g', mvPNeEval, adjLeSm⟩ := exCommuteStab (fun z => (L z).map h) D fun z => congrArg (isHomA h) (hL z)
  refine ⟨⟨ofFnUnits _ D, one35 _ D, co, optionEquivLeftCoeff, g, g', mvPNeEval, adjLeSm, fun ξ ε => ?_, fun z => ?_⟩, fun _ => rfl⟩
  · have := (isHomIff h).2 (castGtNe ξ ε)
    have inv : ∀ η, Units.map (appIdSub Φ).toMonoidHom (ofFnUnits L D η)⁻¹ = (ofFnUnits (fun z => (L z).map h) D η)⁻¹ :=
      fun η => (map_inv _ _).trans (congrArg _ (unitsE L D h η))
    rwa [isHomEqSgSub, (Units.map _).map_mul, (Units.map _).map_mul, inv, inv, unitsE L D h] at this
  · have := (isHomIff h).2 (pt z)
    rwa [isHomEqSgSub, unitsE L D h] at this
/-- 借助单调性证明PrimeSubfieldCond_29。 -/
theorem maxFilterUpwards : PrimeSubfieldCond_29 := by
  intro p _ m Ω M κ X Φ h hp
  obtain ⟨c₁, castGtNe⟩ := X.wittSF3 hp
  obtain ⟨c₂, pt⟩ := X.neZeroNeZero hp
  refine ⟨max c₁ c₂, ?_⟩
  filter_upwards [castGtNe, pt] with D castGtNe pt
  refine existsHomogUnits X.finsuppEqAdd (fun z => (X.stabEq2 z).trans (X.stabEq2 0).symm) h (fun ξ ε => ?_) fun z => ?_
  · exact (castGtNe (ξ, ε)).mono (by gcongr; exact le_max_left _ _)
  · exact (pt z).mono (by gcongr; exact le_max_right _ _)
end Arithmetic.AllDegreesForm.DyadSample.DepFact_2
end
end

/- P.M74065 -/
/- 把素数幂层的滤过规则扩充到维特向量。 -/
section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFact_2
/-- 由h₁推出PrimeNeZeroCond_57。 -/
theorem arithAllDegreesForm_55 (h : ArithAllDegreesFormCond_84) (h₁ : PrimeSubfieldCond_29) (h₂ : PrimeNeZeroCond_77) (h₃ : PrimeDepCond_16)
    (h₄ : PrimeNeZeroCond_78) (h₅ : PrimeNeZeroCond_79) : Arithmetic.AllDegreesForm.PrimeNeZeroCond_57 :=
  h h₁ h₂ h₃ h₄ h₅
end Arithmetic.AllDegreesForm.DyadSample.DepFact_2
end

/- P.M79757 -/
/- 把素数幂层的滤过规则扩充到维特向量。 -/
section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFact_2
/-- 由depElimInr_2推出PrimeNeZeroCond_57。 -/
theorem arithAllDegreesForm_49 : Arithmetic.AllDegreesForm.PrimeNeZeroCond_57 :=
  arithAllDegreesForm_55 depElimInr_2 maxFilterUpwards castNonnegConst depKey_2 depCone coneShift
end Arithmetic.AllDegreesForm.DyadSample.DepFact_2
end

/- P.M17792 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF APF.Ultralimits NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
/-- 要求E'等条件同时成立。 -/
def DataResCond_3 : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFil k R H N z) (π : A.prodMes),
    2 * H < (π.1 : ℕ) → (∃ E' : BinFm.Data (A.A₀.res π.1).M k, C.E.ResH π E') ∧
      Function.Injective (fun v => (N v : ZMod π.1))
/-- 要求FMS.rank等条件同时成立。 -/
def PrimesDataCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (P : Nat.Primes) (s : Finset (A.psIdl →+* WittField P))
    (E' : (A.psIdl →+* WittField P) → BinFm.Data (A.A₀.res P).M k) (e : ℕ), (∀ τ ∈ s, E.ResH ⟨P, τ⟩ (E' τ)) →
    (∀ τ ∈ s, FMS.rank (E.sections e) ≤ FMS.rank ((E' τ).sections e)) ∧
    ∑ τ ∈ s, (FMS.rank ((E' τ).sections e) - FMS.rank (E.sections e)) ≤
      A.dim * (A.B.localReal P (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e))
        ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R))).toReal
/-- 要求距离的上界。 -/
def DataResCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (π : A.prodMes) (E' : BinFm.Data (A.A₀.res π.1).M k) (s : A.psIdl), E.ResH π E' →
    E'.saMvP (Pair.rkBd π s, 1) →
    dist (A.reduceFil π (E.rHBd ((s : A.F), 1))) (E'.rHBd (Pair.rkBd π s, 1)) ^ 2 ≤
      4 * E.sumR * ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank ((E'.sections (j + 1))) - FMS.rank (E.sections (j + 1)))
/-- 要求evalE7恒等式。 -/
def DataResCond_2 : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFil k R H N z) (π : A.prodMes)
    (E' : BinFm.Data (A.A₀.res π.1).M k) (s : A.psIdl), C.E.ResH π E' → Function.Injective (fun v => (N v : ZMod π.1)) →
    E'.saMvP (Pair.rkBd π s, 1) →
    evalE7 π.1 (fun v => oneCl (N v : ZMod π.1)) (fun v => A.reduceFil π (z v)) (onePointSubfield_2 (π.2 s)) =
      E'.rHBd (Pair.rkBd π s, 1)
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end

/- P.M05300 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm SMS.Sub
namespace DegLamCond
variable (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 改写后证明A.dg.deg恒等式。 -/
theorem deg8 (e : ι ≃ κ) {S : A.M.Sub ι} (hS : A.B.toGsGeo.StepGen S) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) : A.dg.deg T = A.dg.deg S := by
  rw [← A.dg.reindex e S hS]
  have act : ∀ x : ι → A.M.W, arAct A.M.W (reindexMat A.F e) x = fun k => x (e.symm k) :=
    arAct10 e.symm _ (fun k => by simp [reindexMat]) fun k i hi => by
      simp only [reindexMat, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  refine congrArg _ (aEqB fun x => (h x).trans ?_)
  constructor
  · exact fun hx => ⟨_, hx, by simp [act]⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [act] using hy
/-- 由线性关系推出A.dg.deg为零。 -/
theorem degEqZero3 [IsEmpty ι] (S : A.M.Sub ι) : A.dg.deg S = 0 := by
  have eq : ∀ S' : A.M.Sub ι, S' = ⊥ := fun S' => aEqB fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S'.1.zero_mem⟩
  have hS : A.B.toGsGeo.StepGen S := eq S ▸ SMS.GeneratedBy.bot ι
  have h := A.dg.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (SMS.GeneratedBy.dirSubmodules hS hS)
  rw [eq (SMS.Sub.map _ _), ← eq S, A.dg.directSum S S hS hS] at h
  linarith
/-- 改写后证明A.dg.deg恒等式。 -/
theorem subEqDeg (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.B.toGsGeo.StepGen (S j)) →
    A.dg.deg (SMS.Sub.pi S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι,
    (∀ j, A.B.toGsGeo.StepGen (S j)) → A.dg.deg (SMS.Sub.pi S : A.M.Sub (ι × J)) = ∑ j,
        A.dg.deg (S j))
    ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine deg8 A ((Equiv.refl ι).prodCongr e) (SMS.GeneratedBy.prodSubms fun j => hS (e j)) fun x => ?_
    rw [smsIff, smsIff]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (degEqZero3 A _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.B.toGsGeo.StepGen (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← A.dg.directSum _ _ (hS none) (SMS.GeneratedBy.prodSubms hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine deg8 A e (SMS.GeneratedBy.dirSubmodules (hS none) (SMS.GeneratedBy.prodSubms hS')) fun x => ?_
    rw [smsIff, dirIffInl, smsIff, Option.forall]
    rfl
/-- 改写后证明A.dg.deg恒等式。 -/
theorem deg3 {U : ι → A.M.Sub Unit} (h : ∀ j, A.B.toGsGeo.StepGen (U j)) :
    A.dg.deg (BinFm.piSp U) = ∑ j, A.dg.deg (U j) := by
  rw [← subEqDeg A ι U h]
  refine deg8 A (Equiv.uniqueProd ι Unit) (SMS.GeneratedBy.prodSubms h) fun x => ?_
  rw [smsIff, BinFm.iffEquiv]
  rfl
/-- 改写后证明A.D恒等式。 -/
theorem iocEq_5 (y : A.M.F) {R : ℕ} (hy : IntStep y R) :
    A.D y = -∑ j ∈ Finset.range (2 * R), A.idlEqP (y.step ((R : ℝ) - j)) := by
  rw [SmMask.D, hy.stepEqIoc A.idlEqP A.degEqZero A.degEqZero2,
    RedEmptyLeft.iocEqRange R fun a => A.idlEqP (y.step a)]
end DegLamCond
open DegLamCond in
/-- 改写后证明DegLamCond。 -/
theorem lamDegEq : DegLamCond := by
  intro A k E
  rw [RedEmptyLeft.lam, deg3 A (U :=
      fun i : RedEmptyLeft.TruncCarrier E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [iocEq_5 A (E.z v) (E.int v), neg_neg, Finset.sum_range]
  rfl
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
namespace LogFinrankLogCond
/-- 用反证法证明maxAbs至少为一。 -/
theorem oneBound_219 {t : Matrix (Fin 2) (Fin 2) ℤ} (h : t.det = 1) : 1 ≤ maxAbs t := by
  by_contra hlt
  have h0 : ∀ i j, t i j = 0 := fun i j => by
    have hle := Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (t p.1 p.2).natAbs)
        (Finset.mem_univ (i, j))
    unfold maxAbs at hlt
    exact Int.natAbs_eq_zero.1 (by simp only at hle; omega)
  rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at h
  simp at h
/-- 改写后证明C.E.saMvP。 -/
theorem exMvPEval {A : SmMask} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFil k R H N z)
    {s : A.psIdl}
    (hs : ∀ v, s ≠ N v) : C.E.saMvP ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.degNeEval v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [BinFm.Data.degNeEval, C.E.cast v, C.exIsFac v, matZ, PrimesMass.exMvIdeal, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))
/-- 用归纳法证明属于Finset.range。 -/
theorem rangeLeDeg_2 (step : SubBigOperators.DegLogCond) (zero : SubBigOperators.SubDegCond_2) {A : SmMask} {k : ℕ}
    (E : A.B.SuppDeg k)
    (s : A.psIdl) (hp : E.saMvP ((s : A.F), 1)) (n : ℕ) :
    -∑ j ∈ Finset.range n, A.idlEqP ((E.sections (j + 1)).map (monomialRow ((s : A.F), 1) (j + 1))) ≤
      -A.dg.deg (SubBigOperators.subAux_80 E s n) + (n : ℝ) ^ 2 * Real.log 2 := by
  induction n with
  | zero => simp [zero A]
  | succ n ih =>
    have h := step A E s hp n
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith
/-- 由线性关系推出对数的上界。 -/
theorem logBd31 {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + 2 * x) ≤ 2 * x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 2 * x)
  linarith
end LogFinrankLogCond
open LogFinrankLogCond in
/-- 用反证法证明LogFinrankLogCond。 -/
theorem fiberSumMap : SubBigOperators.SupportMonomialCond_3 → SubBigOperators.RangeMatrixCond → SubBigOperators.SubDegCond_2 →
    SubBigOperators.DegLogCond →
    SubBigOperators.SubDegCond_3 → SubBigOperators.PrimesLogCond_2 → LogFinrankLogCond := by
  intro fiber sum zero step taylor gam A k R H N z C s hs
  obtain ⟨hf, hl⟩ := fiber A C s hs
  refine ⟨hf, hl, ?_⟩
  have hp := exMvPEval C hs
  have hR : C.E.sumR = k * R := by simp [BinFm.Data.sumR, C.range]
  have hx : (C.E.sumR : ℝ) = k * R := by exact_mod_cast hR
  rw [SmMask.SaturatedFil.fiber, sum A C.E _ hp]
  have hD : 0 ≤ ∑ v, A.D (z v) :=
    Finset.sum_nonneg fun v _ => A.valNonneg4 (C.lab v ▸ C.E.fin v)
  rcases Nat.eq_zero_or_pos C.E.sumR with h0 | h1
  · have hk : (k : ℝ) * R = 0 := by rw [← hx, h0]; simp
    simp only [h0, mul_zero, Finset.range_zero, Finset.sum_empty, neg_zero, logAux_6, hk]
    simpa using hD
  · have rangeEqSub := rangeLeDeg_2 step zero C.E s hp (2 * C.E.sumR)
    have hw : A.B.toGsGeo.StepGen (C.E.sections (2 * C.E.sumR)) :=
      (C.E.submSys2 (fun v => (C.E.fin v).2) (2 * C.E.sumR) (2 * C.E.sumR)).2
    have aevalId6L := taylor A s (2 * C.E.sumR) (C.E.sections (2 * C.E.sumR)) hw
    have idealIdentity := gam A C.E (2 * C.E.sumR) ∅ h1 (by omega)
    simp only [C.lab, C.diteEqLeftConstEq, Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at idealIdentity
    unfold SubBigOperators.subAux_80 at rangeEqSub
    push_cast at rangeEqSub aevalId6L idealIdentity
    rw [hx] at rangeEqSub aevalId6L idealIdentity
    obtain ⟨v⟩ : Nonempty (Fin k) := by
      by_contra hNeA
      rw [not_nonempty_iff] at hNeA
      simp [BinFm.Data.sumR] at h1
    have hH : (1 : ℝ) ≤ H := by
      have := (oneBound_219 (C.E.one v)).trans (C.diteEqLeftConstEq ▸ C.E.bound v)
      exact_mod_cast this
    have hx1 : (1 : ℝ) ≤ k * R := by rw [← hx]; exact_mod_cast h1
    have hL2 : Real.log 2 ≤ Real.log (2 * H * (k * R)) :=
      Real.log_le_log two_pos (by nlinarith)
    have hl2Aux := Real.log_two_gt_d9
    have diffExp := logBd31 (by linarith : (0 : ℝ) ≤ k * R)
    set x : ℝ := k * R
    set L := Real.log (2 * H * x)
    have h2 : x ^ 2 * Real.log 2 ≤ x ^ 2 * L := by gcongr
    have h3 : x * Real.log (1 + 2 * x) ≤ x * (2 * x) := by gcongr
    have h4 : x ^ 2 ≤ x ^ 2 * (3 / 2 * L) := by
      have : (1 : ℝ) ≤ 3 / 2 * L := by linarith
      nlinarith
    unfold logAux_6
    nlinarith
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF APF.Ultralimits NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace DataResCond_3
/-- 由线性关系推出该结论。 -/
theorem subDivisibility_11 {P H : ℕ} {a b : ℤ} (hab : a ≠ b) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hP : 2 * H < P) :
    ¬ (P : ℤ) ∣ a - b := by
  intro h
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have hle : (P : ℤ) ≤ |a - b| := Int.le_of_dvd hpos ((dvd_abs _ _).2 h)
  have hPz : 2 * (H : ℤ) < P := by exact_mod_cast hP
  linarith [abs_sub a b]
/-- 用反证法证明Function.Injective。 -/
theorem injectiveGtZMod_9 {P H k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) (hle : ∀ v, |N v| ≤ H)
    (hP : 2 * H < P) : Function.Injective (fun v => (N v : ZMod P)) := by
  intro v w h
  by_contra hvw
  refine subDivisibility_11 (fun e => hvw (hN e)) (hle v) (hle w) hP ?_
  rw [← CharP.intCast_eq_zero_iff (ZMod P) P]
  push_cast
  exact sub_eq_zero.2 h
end DataResCond_3
open DataResCond_3 in
/-- 改写后证明DataResCond_3。 -/
theorem pairwiseSubDivisibility : DataResCond_3 := by
  intro A k R H N z C π hP
  have hNeA : Pairwise fun v w => ¬ ((π.1 : ℕ) : ℤ) ∣ N v - N w := fun v w hvw =>
    subDivisibility_11 (fun e => hvw (C.inj e)) (C.le v) (C.le w) hP
  refine ⟨⟨⟨fun v => matZ _ (C.E.exIsFac v), fun v => ?_, fun v w hvw e => hNeA hvw ?_,
    fun v => A.reduceFil π (C.E.z v), C.E.R, fun v => A.suppRes π (C.E.int v)⟩, fun _ => rfl,
        fun _ => rfl, rfl⟩,
    injectiveGtZMod_9 C.inj C.le hP⟩
  · rw [← Int.cast_det, C.E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (AlgClosZMod π.1) (π.1 : ℕ)]
    simp only [matZ, Matrix.map_apply, C.exIsFac, PrimesMass.exMvIdeal] at e
    simp at e
    push_cast
    exact sub_eq_zero.2 e.symm
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF APF.Ultralimits NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
namespace DataResCond
variable {A : SmMask}
/-- 改写后证明A.B.red的上界。 -/
theorem redBd (π : A.prodMes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.psIdl)
    (S : A.M.Sub κ) :
    A.B.red π (S.comap (mvPolyFractionRing t)) ≤ (A.B.red π S).comap (t.map π.rkBd) := by
  rw [← SMS.Sub.comapSmIff3]
  exact (A.B.pairMatrix π t _).trans ((A.B.red π).monotone (SMS.Sub.comapLeB _ _))
/-- 分情形证明A.B.red的上界。 -/
theorem redLeLam (π : A.prodMes) {k : ℕ} (z : Fin k → A.M.F) (R : Fin k → ℕ) :
    A.B.red π (RedEmptyLeft.lam z R) ≤ RedEmptyLeft.lam (fun v => A.reduceFil π (z v)) R := by
  refine le_iInf fun j => ((A.B.red π).monotone (iInf_le _ j)).trans ?_
  have h := redBd π (fun (_ : Unit) i => if i = j then (1 : A.psIdl) else 0)
      ((z j.1).step (R j.1 - j.2))
  have e₁ : mvPolyFractionRing (fun (_ : Unit) i => if i = j then (1 : A.psIdl) else 0) = fun _ i => if i =
      j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [mvPolyFractionRing, Matrix.map, hi]
  have e₂ : Matrix.map (fun (_ : Unit) i => if i = j then (1 : A.psIdl) else 0) π.rkBd =
      fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [Matrix.map, hi]
  rw [e₁, e₂] at h
  convert h using 2 <;> congr 1 <;> funext _ i <;> congr
/-- 逐点验证A.B.red的上界。 -/
theorem resBd {k : ℕ} (E : A.B.SuppDeg k) {π : A.prodMes} {E' : BinFm.Data (A.rkBd π).M k}
    (h : E.ResH π E') (e : ℕ) :
    A.B.red π (E.sections e) ≤ E'.sections e := by
  rw [RedEmptyLeft.lam7 E.toData E.cast E.one, RedEmptyLeft.lam7 E' h.1 E.one, h.2.2,
      funext h.2.1]
  have h₁ := redBd π (matZ A.psIdl (RedEmptyLeft.co E.exIsFac E.R e)) (RedEmptyLeft.lam E.z E.R)
  have e₁ : mvPolyFractionRing (matZ A.psIdl (RedEmptyLeft.co E.exIsFac E.R e)) =
      matZ A.F (RedEmptyLeft.co E.exIsFac E.R e) := by
    ext i j
    simp [mvPolyFractionRing, matZ]
  have e₂ : (matZ A.psIdl (RedEmptyLeft.co E.exIsFac E.R e)).map π.rkBd =
      matZ _ (RedEmptyLeft.co E.exIsFac E.R e) := by
    ext i j
    simp [matZ]
  rw [e₁, e₂] at h₁
  exact h₁.trans (SMS.Sub.monotoneSetoid _ (redLeLam π E.z E.R))
/-- 改写后证明RLat.rel的上界。 -/
theorem relBd16 {k : ℕ} (E : A.B.SuppDeg k) {π : A.prodMes} {E' : BinFm.Data (A.rkBd π).M k}
    (h : E.ResH π E') (s : A.psIdl)
    (e : ℕ) :
    RLat.rel ((E'.sections e).map (monomialRow (π.rkBd s, 1) e) : (A.rkBd π).M.Sub Unit)
      (A.polyE π ((E.sections e).map (monomialRow ((s : A.F), 1) e))) ≤
          FMS.rank (E'.sections e) - FMS.rank (E.sections e) := by
  have low := A.B.pairMatrix π (monomialRow (s, 1) e) (E.sections e)
  rw [BinFm.mat69, mvPolyFractionRing, BinFm.mat69, map_one, map_one] at low
  refine (RLat.relBd _ low).trans ?_
  rw [← FMS.rel4, ← A.B.rank_red π (E.sections e), ← FMS.relEqSub (resBd E h e)]
  exact ENNReal.toReal_mono (FMS.relNe _ _) (MSys.relBd5 _ _ _ _)
/-- 化简后证明E.saMvP。 -/
theorem exMvPEval {k : ℕ} (E : A.B.SuppDeg k) {π : A.prodMes} {E' : BinFm.Data (A.rkBd π).M k} (h : E.ResH π E')
    {s : A.psIdl}
    (hs : E'.saMvP (π.rkBd s, 1)) : E.saMvP ((s : A.F), 1) := by
  refine ⟨fun h₀ => one_ne_zero (congrArg Prod.snd h₀), fun v h₀ => hs.2 v ?_⟩
  have int : (E.exIsFac v 0 0 : A.psIdl) * s + (E.exIsFac v 0 1 : A.psIdl) = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [BinFm.Data.degNeEval, E.cast v, matZ] using h₀
  simpa [BinFm.Data.degNeEval, h.1 v, matZ] using congrArg π.rkBd int
end DataResCond
open DataResCond in
/-- 由多项式不等式推出DataResCond。 -/
theorem distLeRange : DataResCond := by
  intro A k E π E' s h hs'
  have hp := exMvPEval E h hs'
  have hCardLeR : E'.sumR = E.sumR := by rw [BinFm.Data.sumR, h.2.2, BinFm.Data.sumR]
  have hx : StepLog (E'.rHBd (π.rkBd s, 1)) 1 E.sumR :=
    suppMonomialIff.2 (hCardLeR ▸ E'.stepVarEq hs' ▸ E'.oneInfty hs'.1)
  have hy : StepLog (A.reduceFil π (E.rHBd ((s : A.F), 1))) 1 E.sumR :=
    suppMonomialIff.2 (SmMask.suppRes π (E.stepVarEq hp ▸ E.oneInfty hp.1))
  have mean : (E'.rHBd (π.rkBd s, 1)).mom1 = (A.reduceFil π (E.rHBd ((s : A.F), 1))).mom1 := by
    rw [SmMask.resE2, ← E.stepVarEq hp, ← E'.stepVarEq hs', E.sum3 hp.1, E'.sum3 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact SmMask.resE2 π (E.z v)
  have l1 : ∫ a, RLat.rel ((E'.rHBd (π.rkBd s, 1)).step a)
      ((A.reduceFil π (E.rHBd ((s : A.F), 1))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank (E'.sections (j + 1)) - FMS.rank (E.sections (j + 1))) := by
    rw [intEqIoc one_pos (r := E.sumR) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => RLat.relEqZero (by rw [hy.exComputableCase.low a (mul_one (E.sumR : ℝ) ▸ ha)]; exact
                                          le_top))
      (fun a ha => RLat.relEqZero (by rw [hx.2.2 a (mul_one (E.sumR : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [RedEmptyLeft.iocEqRange _
      fun a => RLat.rel ((E'.rHBd (π.rkBd s, 1)).step a) ((A.reduceFil π (E.rHBd ((s : A.F), 1))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [SmMask.resEqRed, RedEmptyLeft.stepEqAdd E.toData hp, ← hCardLeR,
        RedEmptyLeft.stepEqAdd E' hs']
    exact relBd16 E h s _
  have law := (L2F.distLeMes hx.exComputableCase hy.exComputableCase).1
  rw [L2F.mesEqRel mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.sumR.cast_nonneg (α := ℝ))]
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF APF.Ultralimits NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
namespace DataResCond_2
/-- 化简后证明homCoords恒等式。 -/
theorem pairEq_8 {A : SmMask} (π : A.prodMes) (s : A.psIdl) : homCoords (onePointSubfield_2 (π.2 s)) =
    (Pair.rkBd π s, 1) := by
  simp [onePointSubfield_2, homCoords, Pair.rkBd, WittVector.constantCoeff_apply]
end DataResCond_2
open DataResCond_2 in
/-- 改写后证明DataResCond_2。 -/
theorem injInjective_2 : DataResCond_2 := by
  intro A k R H N z C π E' s hred hinj hoff
  have inj : Function.Injective (fun v => oneCl (N v : ZMod π.1)) :=
    Ultralimits.PrimesMass.injGtMod.comp hinj
  unfold evalE7
  rw [ResGeo.singleLeZeroLeEq π.1 _ _ _ E' (fun v => oneCl (N v : ZMod π.1)) (fun v => by simp)
      (fun v => ?_)
    (fun v => ?_), pairEq_8, E'.stepVarEq hoff]
  · simp [BinFm.Data.degNeEval, hred.1 v, C.exIsFac v, matZ, oneCl, homCoords]
  · rw [inj.extend_apply, hred.2.1 v, C.lab v]
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end
end

/- P.M53998 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
namespace PrimesBelowCond
variable {A : SmMask} {k : ℕ}
open Classical in
/-- 按条件分段定义intCoeff。 -/
def intCoeff (E : A.B.SuppDeg k) (π : A.prodMes) : ℝ :=
  if h : ∃ E' : BinFm.Data (A.A₀.res π.1).M k, E.ResH π E' then
    ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank (h.choose.sections (j + 1)) - FMS.rank (E.sections (j + 1)))
  else 0
/-- 由A.B.localReal构造nNeValuation。 -/
def nNeValuation (E : A.B.SuppDeg k) (P : Nat.Primes) (j : ℕ) : ℝ :=
  (A.B.localReal P (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R (j + 1)))
    ((⊤ : A.M.Sub (Fin (j + 1))).directSum (RedEmptyLeft.lam E.z E.R))).toReal
/-- 以求和定义imageSubsetLhs。 -/
def imageSubsetLhs (E : A.B.SuppDeg k) (P : Nat.Primes) : ℝ := ∑ j ∈ Finset.range (2 * E.sumR), nNeValuation E P j
/-- 由E.submSys2推出A.B.toGsGeo.StepGen。 -/
theorem finAux_5 (E : A.B.SuppDeg k) (e : ℕ) : A.B.toGsGeo.StepGen (E.sections e) :=
  (E.submSys2 (fun v => (E.fin v).2) e e).2
/-- 改写后证明intCoeff恒等式。 -/
theorem rangeEq_46 (E : A.B.SuppDeg k) {π : A.prodMes} (h : ∃ E' : BinFm.Data (A.A₀.res π.1).M k, E.ResH π E') :
    intCoeff E π = ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank (h.choose.sections (j + 1)) - FMS.rank (E.sections (j + 1))) := by
  rw [intCoeff, dif_pos h]
/-- 分情形证明intCoeff非负。 -/
theorem valNonneg65 (length : SubBigOperators.PrimesDataCond) (E : A.B.SuppDeg k) (π : A.prodMes) : 0 ≤ intCoeff E π := by
  by_cases h : ∃ E' : BinFm.Data (A.A₀.res π.1).M k, E.ResH π E'
  · rw [rangeEq_46 E h]
    refine Finset.sum_nonneg fun j _ => sub_nonneg.2 ?_
    exact (length A E π.1 {π.2} (fun _ => h.choose) (j + 1) (by simpa using h.choose_spec)).1 π.2
      (Finset.mem_singleton_self _)
  · rw [intCoeff, dif_neg h]
/-- 由sum_nonneg推出imageSubsetLhs非负。 -/
theorem valueNonneg_130 (E : A.B.SuppDeg k) (P : Nat.Primes) : 0 ≤ imageSubsetLhs E P :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
/-- 用反证法证明属于intCoeff。 -/
theorem sumLeDim (length : SubBigOperators.PrimesDataCond) (E : A.B.SuppDeg k) (P : Nat.Primes)
    (s : Finset (A.psIdl →+* WittField P)) : ∑ τ ∈ s, intCoeff E ⟨P, τ⟩ ≤ A.dim * imageSubsetLhs E P := by
  classical
  set t := s.filter fun τ => ∃ E' : BinFm.Data (A.A₀.res P).M k, E.ResH ⟨P, τ⟩ E'
  have split : ∑ τ ∈ s, intCoeff E ⟨P, τ⟩ = ∑ τ ∈ t, intCoeff E ⟨P, τ⟩ := by
    refine (Finset.sum_filter_of_ne fun τ _ hNeA => ?_).symm
    by_contra h
    exact hNeA (by rw [intCoeff, dif_neg h])
  rw [split]
  rcases t.eq_empty_or_nonempty with ht | ⟨τ₀, isSymmAux_32⟩
  · rw [ht, Finset.sum_empty]
    exact mul_nonneg (le_trans zero_le_one A.one_le_dim) (valueNonneg_130 E P)
  have h₀ := (Finset.mem_filter.1 isSymmAux_32).2
  let E' : (A.psIdl →+* WittField P) → BinFm.Data (A.A₀.res P).M k := fun τ =>
    if h : ∃ E' : BinFm.Data (A.A₀.res P).M k, E.ResH ⟨P, τ⟩ E' then h.choose else h₀.choose
  have red : ∀ τ ∈ t, E.ResH ⟨P, τ⟩ (E' τ) := fun τ hτ => by
    have h := (Finset.mem_filter.1 hτ).2
    simp only [E', dif_pos h]
    exact h.choose_spec
  have powNeZero : ∀ τ ∈ t, intCoeff E ⟨P, τ⟩ =
      ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank ((E' τ).sections (j + 1)) - FMS.rank (E.sections (j + 1))) := fun τ hτ => by
    have h := (Finset.mem_filter.1 hτ).2
    rw [rangeEq_46 E h]
    simp only [E', dif_pos h]
  rw [Finset.sum_congr rfl powNeZero, Finset.sum_comm, imageSubsetLhs, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (length A E P t E' (j + 1) red).2
/-- 由线性关系推出属于imageSubsetLhs。 -/
theorem logBound_128 (gam : SubBigOperators.PrimesLogCond_2) (E : A.B.SuppDeg k) (t : Finset Nat.Primes) :
    ∑ P ∈ t, imageSubsetLhs E P * Real.log (P : ℕ) ≤
      2 * E.sumR * (∑ v, A.D (E.z v) + 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) := by
  rcases Nat.eq_zero_or_pos E.sumR with h0 | hpos
  · simp [imageSubsetLhs, h0]
  have powNeZero : ∀ j ∈ Finset.range (2 * E.sumR), ∑ P ∈ t, Real.log (P : ℕ) * nNeValuation E P j ≤
      ∑ v, A.D (E.z v) + 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) := fun j hj => by
    have hj' : j + 1 ≤ 2 * E.sumR + 1 := by have := Finset.mem_range.1 hj; omega
    have low := gam A E (j + 1) t hpos hj'
    have top := A.dg.nonpos _ (finAux_5 E (j + 1))
    simp only [Finset.sum_neg_distrib] at low
    unfold nNeValuation
    linarith
  calc ∑ P ∈ t, imageSubsetLhs E P * Real.log (P : ℕ)
      = ∑ j ∈ Finset.range (2 * E.sumR), ∑ P ∈ t, Real.log (P : ℕ) * nNeValuation E P j := by
        simp only [imageSubsetLhs, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ _j ∈ Finset.range (2 * E.sumR), (∑ v, A.D (E.z v) + 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) :=
        Finset.sum_le_sum powNeZero
    _ = 2 * E.sumR * (∑ v, A.D (E.z v) + 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
/-- 化简后证明C.E.sumR恒等式。 -/
theorem rangeInclusionCast {R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFil k R H N z) : C.E.sumR = k * R := by
  simp [Data.sumR, C.range]
/-- 改写后证明E'.saMvP。 -/
theorem pairFinrankBound {R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFil k R H N z) (π : A.prodMes)
    (E' : BinFm.Data (A.A₀.res π.1).M k) (hE : C.E.ResH π E') (s : A.psIdl)
    (unit : ∀ v, IsUnit (π.2 s - (N v : WittField π.1))) : E'.saMvP (Pair.rkBd π s, 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have hu := ((unit v).map (WittVector.constantCoeff (p := π.1))).ne_zero
  rw [map_sub, map_intCast] at hu
  simpa [Data.degNeEval, hE.1 v, C.exIsFac v, PrimesMass.exMvIdeal, Pair.rkBd, sub_eq_add_neg] using hu
end PrimesBelowCond
open PrimesBelowCond in
/-- 由多项式不等式推出PrimesBelowCond。 -/
theorem valueNonnegUnit (data : SubBigOperators.DataResCond_3) (length : SubBigOperators.PrimesDataCond) (fiber : SubBigOperators.DataResCond)
    (powLeDist : SubBigOperators.DataResCond_2) (gam : SubBigOperators.PrimesLogCond_2) : PrimesBelowCond := by
  intro A k R H N z C
  have rr : (C.E.sumR : ℝ) = k * R := by exact_mod_cast rangeInclusionCast C
  refine ⟨intCoeff C.E, imageSubsetLhs C.E, ⟨valNonneg65 length C.E, sumLeDim length C.E⟩,
    ⟨valueNonneg_130 C.E, fun t => ?_⟩, fun P s hP unit => ?_⟩
  · refine (logBound_128 gam C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.lab
    simp only [hz, C.diteEqLeftConstEq, rr, logAux_6]
    have kronMapEqTr : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤ 2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  · obtain ⟨hex, inj⟩ := data A C P hP
    have off := pairFinrankBound C P hex.choose hex.choose_spec s unit
    rw [powLeDist A C P hex.choose s hex.choose_spec inj off, rangeEq_46 C.E hex, ← rr]
    exact fiber A C.E P hex.choose s hex.choose_spec off
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M68176 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF APF.Ultralimits NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
namespace PrimesDataCond
section Over
variable {A₀ : AGG} {F : Type} [Field F] [NumberField F] (B : NumberFieldPrimesPlaceDegData A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]
omit [NumberField F] [Fintype ι] [Fintype κ] in
/-- 用外延性验证matZ恒等式。 -/
theorem finrankBoundEq_10 (π : Pair F) (t : Matrix κ ι ℤ) : (matZ (𝓞 F) t).map π.rkBd = matZ (AlgClosZMod π.1) t := by
  ext i j
  simp [matZ]
omit [NumberField F] [Fintype ι] [Fintype κ] in
/-- 用外延性验证mvPolyFractionRing恒等式。 -/
theorem matrixEq_108 (t : Matrix κ ι ℤ) : mvPolyFractionRing (matZ (𝓞 F) t) = matZ F t := by
  ext i j
  simp [matZ, mvPolyFractionRing]
/-- 化简后证明B.red的上界。 -/
theorem redBd2 (π : Pair F) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    (B.red π S).map (matZ _ t) ≤ B.red π (S.map (matZ F t)) := by
  simpa only [finrankBoundEq_10, matrixEq_108] using B.pairMatrix π (matZ (𝓞 F) t) S
/-- 改写后证明B.red恒等式。 -/
theorem redEqTop (π : Pair F) : B.red π (⊤ : B.M.Sub ι) = ⊤ :=
  FMS.aEqB4 le_top (by rw [B.rank_red, FMS.rankmass, FMS.rankmass, B.mass, (A₀.res π.1).mass])
omit [Fintype ι] [Fintype κ] in
/-- 由matE112推出matZ恒等式。 -/
private theorem castTransposeEq (R : Type) [CommRing R] (f : κ → ι) : matZ R (mat76 ℤ f) = mat76 R f :=
  matE112 (Int.castRingHom R) f
omit [Fintype ι] [Fintype κ] in
/-- 改写后证明matZ恒等式。 -/
private theorem transpose2 (R : Type) [CommRing R] (f : κ → ι) :
    matZ R (mat76 ℤ f).transpose = (mat76 R f).transpose := by
  rw [← castTransposeEq R]
  rfl
/-- 由symm推出BinFm.piSp恒等式。 -/
private theorem equiv4 {K : Type} [Field K] {M : FMS.{0} K} (U : ι → M.Sub Unit) :
    BinFm.piSp U = Finset.univ.inf fun j => (U j).comap (mat76 K fun _ => j) :=
  (Finset.inf_univ_eq_iInf _).symm
open SMS.Sub in
/-- 改写后证明B.red恒等式。 -/
theorem redEqMonomial (π : Pair F) (U : ι → B.M.Sub Unit) :
    B.red π (BinFm.piSp U) = BinFm.piSp fun j => B.red π (U j) := by
  classical
  rw [equiv4, equiv4]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (univLeB _ _ (matEqOne16 _ ι) fun j => ?_)
  · rw [← castTransposeEq]
    exact comapSmIff3.1 ((redBd2 B π (mat76 ℤ fun _ : Unit => j) _).trans
      ((B.red π).monotone (comapSmIff3.2 (castTransposeEq F _ ▸ Finset.inf_le hj))))
  · rw [← transpose2]
    exact (redBd2 B π (mat76 ℤ fun _ : Unit => j).transpose _).trans
      ((B.red π).monotone (transpose2 F _ ▸ matLeUniv U j))
/-- 改写后证明B.red恒等式。 -/
theorem redEqLam {k : ℕ} (π : Pair F) (z : Fin k → B.M.F) (R : Fin k → ℕ) :
    B.red π (RedEmptyLeft.lam z R) = RedEmptyLeft.lam (fun v => B.reduceFil π (z v)) R := by
  rw [RedEmptyLeft.lam, RedEmptyLeft.lam, redEqMonomial]
  rfl
end Over
variable (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k)
/-- 改写后证明A.B.StepGen。 -/
theorem subDirectSumSubms_3 (e : ℕ) : A.B.StepGen ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R)) :=
  SMS.GeneratedBy.dirSubmodules (SMS.GeneratedBy.top _) (by
    rw [RedEmptyLeft.lam, equiv4]
    exact SMS.GeneratedBy.infGtPow _ fun i _ => ((E.fin i.1).2 _).comap _)
/-- 逐点验证秩恒等式。 -/
theorem subEqRes (π : A.prodMes) (E' : BinFm.Data (A.A₀.res π.1).M k) (h : E.ResH π E') (e : ℕ) :
    FMS.rank (E'.sections e) - FMS.rank (E.sections e) =
      ((A.A₀.res π.1).M.rel
        (A.B.red π (((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R)).map
          (matZ A.F (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e)))))
        ((A.B.red π ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R))).map
          (matZ _ (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e))))).toReal := by
  have hΓ := RedEmptyLeft.lam7 E.toData E.cast E.one e
  have hLe_67 : E'.sections e = (A.B.red π (RedEmptyLeft.lam E.z E.R)).comap (matZ _ (RedEmptyLeft.co E.exIsFac E.R e)) := by
    rw [RedEmptyLeft.lam7 E' h.1 E.one, redEqLam, h.2.2, funext h.2.1]
  have g₁ := RedEmptyLeft.selLeRfl (matZ A.F (RedEmptyLeft.co E.exIsFac E.R e)) (RedEmptyLeft.lam E.z E.R)
  have g₂ := RedEmptyLeft.selLeRfl (matZ (AlgClosZMod π.1) (RedEmptyLeft.co E.exIsFac E.R e))
    (A.B.red π (RedEmptyLeft.lam E.z E.R))
  unfold RedEmptyLeft.evalNeEqSm at g₁ g₂
  rw [← RedEmptyLeft.oneApplyEq] at g₁ g₂
  have below := FMS.rankMapKer (matZ A.F (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e)))
    ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R))
  have above := FMS.rankMapKer (matZ (AlgClosZMod π.1) (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e)))
    (A.B.red π ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R)))
  have sum : A.B.red π ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R)) =
      (⊤ : (A.A₀.res π.1).M.Sub (Fin e)).directSum (A.B.red π (RedEmptyLeft.lam E.z E.R)) := by
    rw [A.B.red_directSum, redEqTop]
  rw [FMS.relEqSub (redBd2 A.B π _ _), A.B.rank_red, hΓ, hLe_67, ← g₁, ← g₂]
  rw [A.B.rank_red] at above
  rw [sum] at above
  rw [sum]
  linarith
end PrimesDataCond
open PrimesDataCond in
/-- 改写后证明PrimesDataCond。 -/
theorem subNonnegTransGe : PrimesDataCond := by
  intro A k E P s E' e h
  have powNeZero := fun τ (hτ : τ ∈ s) => subEqRes A E ⟨P, τ⟩ (E' τ) (h τ hτ) e
  refine ⟨fun τ hτ => sub_nonneg.1 ((powNeZero τ hτ).trans_ge ENNReal.toReal_nonneg), ?_⟩
  have bound := A.B.polyIdBd P s (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e))
    ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R))
  rw [← NumberFieldPrimesPlaceDegData.localReal] at bound
  have fin : A.B.localReal P (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e))
      ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R)) ≠ ∞ := by
    have sum := A.dg.summable (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e)) _ (subDirectSumSubms_3 A E e)
    have hP : ENNReal.ofReal (Real.log P) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast P.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top sum P (by rw [htop, ENNReal.mul_top hP])
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) bound
  rw [ENNReal.toReal_sum fun _ _ => FMS.relNe _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  rw [Finset.sum_congr rfl powNeZero, SmMask.dim]
  exact real
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end

/- P.M42436 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace InjectiveSupportMonomialCond
/-- 化简后证明PrimesMass.exMvIdeal为一。 -/
theorem detEqOne_9 (N : ℤ) : (PrimesMass.exMvIdeal N).det = 1 := by
  simp [PrimesMass.exMvIdeal, Matrix.det_fin_two_of]
/-- 改写后证明maxAbs的上界。 -/
theorem hBoundAux_2 {N : ℤ} {H : ℕ} (hN : |N| ≤ H) (hH : 1 ≤ H) :
    maxAbs (PrimesMass.exMvIdeal N) ≤ H := by
  unfold maxAbs
  refine Finset.sup_le fun p _ => ?_
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [PrimesMass.exMvIdeal]
  all_goals first | exact hH | (rw [Int.abs_eq_natAbs] at hN; exact_mod_cast hN)
/-- 化简后证明乘积不等。 -/
theorem pairwiseNeMul {F : Type} [Field F] [CharZero F] {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective N) :
    Pairwise fun v w => matZ F (PrimesMass.exMvIdeal (N v)) 0 0 * matZ F
        (PrimesMass.exMvIdeal (N w)) 0 1 ≠
      matZ F (PrimesMass.exMvIdeal (N v)) 0 1 * matZ F (PrimesMass.exMvIdeal (N w)) 0 0 := by
  intro v w hvw h
  simp [PrimesMass.exMvIdeal, matZ] at h
  exact hvw (hN h).symm
end InjectiveSupportMonomialCond
open InjectiveSupportMonomialCond in
/-- 改写后证明该结论。 -/
theorem detCastDet : InjectiveSupportMonomialCond := by
  intro A k R H N z hN hle hH hz
  exact ⟨{ E := { g := fun v => matZ A.F (PrimesMass.exMvIdeal (N v))
                  det := fun v => by rw [← Int.cast_det, detEqOne_9, Int.cast_one]; exact one_ne_zero
                  pairwise_point_ne := pairwiseNeMul hN
                  z := z
                  R := fun _ => R
                  int := fun v => (hz v).2
                  exIsFac := fun v => PrimesMass.exMvIdeal (N v)
                  cast := fun _ => rfl
                  one := fun v => detEqOne_9 (N v)
                  fin := fun v => (hz v).1
                  H := H
                  bound := fun v => hBoundAux_2 (hle v) hH }
           exIsFac := fun _ => rfl
           lab := fun _ => rfl
           range := fun _ => rfl
           diteEqLeftConstEq := rfl
           inj := hN
           le := hle }⟩
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
namespace RangeMatrixCond
/-- 改写后证明属于Set.Ioc。 -/
theorem iocIffSub {R j : ℕ} {a : ℝ} : a ∈ Set.Ioc ((R : ℝ) - j - 1) (R - j) ↔ ⌈a⌉ =
    (R : ℤ) - j := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  rfl
/-- 分情形证明A.idlEqP恒等式。 -/
theorem stepEqRange_2 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) {p : A.F × A.F} (hp : E.saMvP p) (a : ℝ) :
    A.idlEqP ((E.rHBd p).step a) = ∑ j ∈ Finset.range (2 * E.sumR),
      (Set.Ioc ((E.sumR : ℝ) - j - 1) (E.sumR - j)).indicator
        (fun _ => A.idlEqP ((E.sections (j + 1)).map (monomialRow p (j + 1)))) a := by
  rw [E.stepEqComapNe hp]
  simp only [Set.indicator_apply, iocIffSub]
  have hidx : E.sectionAt a = ((E.sumR : ℤ) - ⌈a⌉ + 1).toNat := rfl
  generalize E.sectionAt a = e at hidx ⊢
  by_cases h1 : (E.sumR : ℤ) < ⌈a⌉
  · obtain rfl : e = 0 := by omega
    rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by omega), SMS.Sub.sId2 (E.sections 0) ⊥,
        SMS.Sub.subEqBot2,
      A.degEqZero]
  by_cases h2 : ⌈a⌉ ≤ -(E.sumR : ℤ)
  · rw [Finset.sum_eq_zero fun j hj => ite_eq_right (by simp at hj; omega),
        E.top12 hp (by omega), A.degEqZero2]
  · obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    rw [Finset.sum_eq_single_of_mem j (by simp; omega) fun i _ hi => ite_eq_right (by omega),
        ite_eq_left (by omega)]
end RangeMatrixCond
open RangeMatrixCond in
/-- 逐点验证RangeMatrixCond。 -/
theorem integralFinsetSumIntegrable : RangeMatrixCond := by
  intro A k E p hp
  rw [SmMask.D, funext (stepEqRange_2 A E hp), integral_finsetSum _ fun j _ =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul]
  norm_num
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 由线性关系推出SubDegCond_2。 -/
theorem submSystemSub_10 : SubDegCond_2 := by
  intro A S
  rw [SMS.Sub.sId2 S ⊥]
  have hsum : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) =
      A.dg.deg (⊥ : A.M.Sub Unit) + A.dg.deg (⊥ : A.M.Sub (Fin 0)) := by
    rw [← A.dg.directSum ⊥ ⊥ (SMS.GeneratedBy.bot _) (SMS.GeneratedBy.bot _), SMS.Sub.subEqBot12]
  have permAux_11 : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) = A.dg.deg (⊥ : A.M.Sub Unit) := by
    rw [← A.dg.reindex (Equiv.sumEmpty Unit (Fin 0)).symm ⊥ (SMS.GeneratedBy.bot _), SMS.Sub.subEqBot2]
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm Polynomial
namespace DegLogCond
variable {K : Type} [Field K]
/-- 逐点定义toFunTail。 -/
def toFunTail (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun i := Fin.cases (Sum.inl ()) Sum.inr i
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv x := by rcases x with _ | j <;> simp
/-- 用外延性验证乘积为一。 -/
theorem matrixEqOne_82 (e : ℕ) : reindexMat K (toFunTail e).symm * reindexMat K
    (toFunTail e) = 1 := by
  ext i j
  simp [Matrix.mul_apply, reindexMat, Matrix.one_apply, eq_comm]
/-- 用外延性验证乘积为一。 -/
theorem matrixEqOne_41 (e : ℕ) : reindexMat K (toFunTail e) * reindexMat K
    (toFunTail e).symm = 1 := by
  ext i j
  simp [Matrix.mul_apply, reindexMat, Matrix.one_apply, eq_comm]
/-- 用外延性验证乘积恒等式。 -/
theorem matrixEqSupportMonomial_3 (e : ℕ) :
    matZ K (projLeftMat Unit (Fin e)) * reindexMat K (toFunTail e) = monomialRow ((0 : K), 1) (e + 1) := by
  ext u i
  cases i using Fin.cases <;> simp [Matrix.mul_apply, projLeftMat, reindexMat, toFunTail, monomialRow, matZ]
/-- 用外延性验证乘积恒等式。 -/
theorem matrixEqSupportMonomial (e : ℕ) :
    reindexMat K (toFunTail e).symm * matZ K (inclRightMat Unit (Fin e)) = linMat (1 : K) 0 e := by
  ext i j
  simp [Matrix.mul_apply, inclRightMat, reindexMat, toFunTail, linMat, matZ, Fin.ext_iff, eq_comm]
  split_ifs <;> simp_all
/-- 化简后证明symMat恒等式。 -/
theorem matrixEqCoeff_4 (a : K) (n : ℕ) (i j : Fin n) :
    symMat (matrixAux_261 a) n i j = ((X + C a) ^ (j : ℕ)).coeff i := by
  simp [symMat, rowPoly, matrixAux_261]
/-- 用外延性验证乘积为一。 -/
theorem matrixEqOne_56 (a : K) (n : ℕ) :
    symMat (matrixAux_261 a) n * symMat (matrixAux_261 (-a)) n = 1 := by
  rw [← matE16, ← matEqOne3 n]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixAux_261]
/-- 化简后证明乘积为一。 -/
theorem matrixEqOne_77 (a : K) (n : ℕ) :
    symMat (matrixAux_261 (-a)) n * symMat (matrixAux_261 a) n = 1 := by
  simpa using matrixEqOne_56 (-a) n
/-- 用外延性验证乘积恒等式。 -/
theorem add104 (a : K) (e : ℕ) :
    symMat (matrixAux_261 a) (e + 1) * linMat (1 : K) 0 e = linMat 1 a e * symMat (matrixAux_261 a) e := by
  ext i j
  have hdegAux : ((X + C a) ^ (j : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_add_C]
    simp
  have lhs : (symMat (matrixAux_261 a) (e + 1) * linMat (1 : K) 0 e) i j =
      ((X + C a) ^ ((j : ℕ) + 1)).coeff i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
    · simp [matrixEqCoeff_4, linMat]
    · intro k _ hk
      have : (k : ℕ) ≠ j + 1 := fun h => hk (Fin.ext (by simpa using h))
      simp [linMat, this]
    · simp
  rw [lhs, pow_succ', Matrix.mul_apply]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' ((X + C a) ^ (j : ℕ)) hdegAux, Finset.mul_sum,
                finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [matrixEqCoeff_4, mat30, polyMat, mul_left_comm, coeff_C_mul, mul_comm]
  simp
end DegLogCond
open DegLogCond
/-- 用外延性验证DegLogCond。 -/
theorem matrixFinCases : DegLogCond := by
  intro A k E s hs e
  have hσ : ∀ n, mvPolyFractionRing (symMat (matrixAux_261 s) n) = symMat (matrixAux_261 (s : A.F)) n := by
    intro n
    rw [mvPolyFractionRing, mat35]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrixAux_261]
  have hSubmSystemEq_6 : ∀ n, A.B.toGsGeo.StepGen (E.sections n) :=
      fun n => (E.submSys2 (fun v => (E.fin v).2) n n).2
  have hAddEqSubmSystem : A.B.toGsGeo.StepGen (subAux_80 E s (e + 1)) := SMS.GeneratedBy.map _ (hSubmSystemEq_6 _)
  have hMatrixEq_99 : A.B.toGsGeo.StepGen ((subAux_80 E s (e + 1)).map (reindexMat A.F (toFunTail e))) :=
    SMS.GeneratedBy.map _ hAddEqSubmSystem
  have hCutEqMin := A.dg.cut _ hMatrixEq_99
  have hreCore := A.dg.reindex (toFunTail e) _ hAddEqSubmSystem
  have hUnfoldE : 0 ≤ A.B.globalDefect (projLeftMat Unit (Fin e))
      ((subAux_80 E s (e + 1)).map (reindexMat A.F (toFunTail e))) :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have himageA : ((subAux_80 E s (e + 1)).map (reindexMat A.F (toFunTail e))).map
      (matZ A.F (projLeftMat Unit (Fin e))) =
      (E.sections (e + 1)).map (monomialRow ((s : A.F), 1) (e + 1)) := by
    rw [subAux_80, hσ, SMS.Sub.hIdL, SMS.Sub.hIdL, matrixEqSupportMonomial_3, mat38]
    simp [matrixAux_261]
  have hoff : E.saMvP (-(s : A.F), -1) := by
    refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
    have h := hs.2 v
    simp only [BinFm.Data.degNeEval] at h ⊢
    intro h'
    exact h (by linear_combination -h')
  have hflatA : ((subAux_80 E s (e + 1)).map (reindexMat A.F (toFunTail e))).comap
      (matZ A.F (inclRightMat Unit (Fin e))) =
      subAux_80 E s e := by
    rw [SMS.Sub.comapSmE (matrixEqOne_41 e) (matrixEqOne_82 e), SMS.Sub.comapEqV,
      matrixEqSupportMonomial, subAux_80, subAux_80, hσ, hσ,
      SMS.Sub.comapSmE (matrixEqOne_56 _ _) (matrixEqOne_77 _ _),
      SMS.Sub.comapSmE (matrixEqOne_56 _ _) (matrixEqOne_77 _ _),
      SMS.Sub.comapEqV, add104, ← SMS.Sub.comapEqV, BinFm.Data.comapSmId5 _ hoff]
  have hcard : ((Fintype.card (Unit ⊕ Fin e) : ℕ) : ℝ) = e + 1 := by simp [add_comm]
  rw [hreCore, himageA, hflatA, hcard] at hCutEqMin
  unfold SmMask.idlEqP
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
namespace SubDegCond_3
variable {F : Type} [Field F] [NumberField F]
/-- 用外延性验证乘积为一。 -/
theorem mulEqOne_77 {R : Type} [CommRing R] (s : R) : matrixAux_261 s * matrixAux_261 (-s) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixAux_261, Matrix.mul_apply, Fin.sum_univ_two]
/-- 改写后证明Function.Injective。 -/
theorem injectiveMulVec_8 {R : Type} [CommRing R] (s : R) (e : ℕ) :
    Function.Injective (symMat (matrixAux_261 s) e).mulVec := by
  have h : symMat (matrixAux_261 (-s)) e * symMat (matrixAux_261 s) e = 1 := by
    rw [← matE16, mulEqOne_77, matEqOne3]
  intro v w hvw
  have := congrArg (symMat (matrixAux_261 (-s)) e).mulVec hvw
  simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using this
/-- 借助单调性证明共轭绝对值的上界。 -/
theorem houseBound_32 (s : 𝓞 F) (p n q : ℕ) :
    house (((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F)) : F) ≤ n * house (s : F) ^ p := by
  have : ((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F) : F) = (n : F) * (s : F) ^ p := by
    push_cast
    ring
  rw [this, house_nat_mul]
  gcongr
  exact (house_pow _ _).le
/-- 由线性关系推出localHeight的上界。 -/
theorem logBound_357 (s : 𝓞 F) (e : ℕ) (k i : Fin e) :
    localHeight (symMat (matrixAux_261 s) e k i) ≤ e * (Real.log 2 + localHeight s) := by
  set m : ℝ := max 1 (house (s : F)) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hNormLeX : symMat (matrixAux_261 s) e k i =
      s ^ ((i : ℕ) - k) * ((i : ℕ).choose k : 𝓞 F) * 1 ^ (e - 1 - i) :=
    FromColsSubTh.matEqPow7 s 1 k i
  have hch : ((i : ℕ).choose k : ℝ) ≤ 2 ^ e := by
    have h1 := Nat.choose_le_two_pow (i : ℕ) k
    have h2 : 2 ^ (i : ℕ) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) i.2.le
    exact_mod_cast h1.trans h2
  have hpowA : house (s : F) ^ ((i : ℕ) - k) ≤ m ^ e :=
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hm1 (by omega))
  have hB : 1 ≤ 2 ^ e * m ^ e := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ hm1)
  have hle : max 1 (house ((symMat (matrixAux_261 s) e k i : 𝓞 F) : F)) ≤ 2 ^ e * m ^ e := by
    refine max_le hB ?_
    rw [hNormLeX]
    refine (houseBound_32 s _ _ _).trans ?_
    exact mul_le_mul hch hpowA (pow_nonneg (house_nonneg _) _) (by positivity)
  have diffExp := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at diffExp
  unfold localHeight
  rw [← hm]
  linarith
end SubDegCond_3
/-- 由hS推出SubDegCond_3。 -/
theorem logLogBound : SubDegCond_3 := by
  intro A s e S hS
  have h := A.dg.matrixSub_7 (symMat (matrixAux_261 s) e) S (e * (Real.log 2 + localHeight s)) hS
    (SubDegCond_3.injectiveMulVec_8 s e) (SubDegCond_3.logBound_357 s e)
  rwa [Fintype.card_fin] at h
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace MatrixSubCond_5
/-- 用外延性验证matZ恒等式。 -/
theorem matrixEq_379 (K : Type) [Field K] (ι κ : Type) [DecidableEq ι] :
    matZ K (projLeftMat ι κ) = Matrix.fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K) := by
  ext i (j | j) <;> simp [projLeftMat, Matrix.one_apply, eq_comm]
/-- 由线性关系推出对数的上界。 -/
theorem logBd161 (m : ℕ) : m * Real.log 2 ≤ lamBinEnt m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [lamBinEnt]
  · refine mul_le_mul_of_nonneg_left (Real.log_le_log two_pos ?_) (Nat.cast_nonneg m)
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    linarith
end MatrixSubCond_5
open MatrixSubCond_5 in
/-- 由线性关系推出MatrixSubCond_5。 -/
theorem submSystemInf_2 : MatrixSubCond_5 := by
  intro A ι κ _ _ _ _ t Λ hΛ
  set X := RedEmptyLeft.evalNeEqSm (matZ A.F t) Λ
  have hX : A.B.toGsGeo.StepGen X :=
    SMS.GeneratedBy.inf (SMS.GeneratedBy.dirSubmodules (SMS.GeneratedBy.top ι) hΛ) (SMS.GeneratedBy.comap _ (SMS.GeneratedBy.bot κ))
  have cut := A.dg.cut X hX
  have hmapAux : X.map (matZ A.F (projLeftMat ι κ)) = Λ.comap (matZ A.F t) := by
    rw [matrixEq_379]; exact RedEmptyLeft.fromEqSm _ _
  have hbot : A.dg.deg (X.comap (matZ A.F (inclRightMat ι κ)) : A.M.Sub κ) ≤ 0 :=
    A.dg.nonpos _ (SMS.GeneratedBy.comap _ hX)
  have hUnfoldE : 0 ≤ A.B.globalDefect (projLeftMat ι κ) X :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
        ENNReal.toReal_nonneg
  have hmgCore := logBd161 (Fintype.card ι + Fintype.card κ)
  rw [hmapAux, Fintype.card_sum] at cut
  push_cast at hmgCore cut
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end
end
