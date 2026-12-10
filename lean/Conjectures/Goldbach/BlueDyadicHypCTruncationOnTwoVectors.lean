import Conjectures.Goldbach.BlueDyadicHypCTruncationOnTwoVectors.PerronTail

-- 截断估计与 Hardy 空间结论沿用以下已核验社区证明。
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/38571442/lean/Conjectures/Goldbach/BlueSpectralCShortPerronCutoff.lean
-- 本文件补充核条件的算子唯一性，并将渐近余量转为冻结题面的预算。

open Filter
open scoped Topology

theorem operators_eq_of_total {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {ι : Type*} (k : ι → E)
    (total : ∀ x y : E, (∀ i, inner ℂ (k i) x = inner ℂ (k i) y) → x = y)
    (S T : E →L[ℂ] E) (h : ∀ i, S (k i) = T (k i)) : S = T := by
  have hadj : S.adjoint = T.adjoint := by
    apply ContinuousLinearMap.ext
    intro x
    apply total
    intro i
    rw [ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, h i]
  have hh := congrArg ContinuousLinearMap.adjoint hadj
  simpa only [ContinuousLinearMap.adjoint_adjoint] using hh

theorem small_log_error (K U : ℝ) (hU : 0 < U) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      K / (Real.log (N : ℝ)) ^ 16 ≤ 1 / (4 * Real.sqrt (2 * U)) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 16) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (16 : ℕ) ≠ 0)).comp hlog
  have hh : Tendsto (fun N : ℕ => K / (Real.log (N : ℝ)) ^ 16) atTop (𝓝 0) :=
    hp.const_div_atTop K
  have he : 0 < 1 / (4 * Real.sqrt (2 * U)) := by positivity
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hh.eventually_lt_const he)
  exact ⟨M, fun N hN => (hM N hN).le⟩

open ConditionalGoldbach BPC

private theorem hardy_operator_ext {a b : ℝ} (hab : a < b)
    (S T : HardySpace a b →L[ℂ] HardySpace a b)
    (key : ∀ z ∈ strip a b, S (evaluationVector z) = T (evaluationVector z)) : S = T := by
  apply operators_eq_of_total (fun z : ↥(strip a b) => evaluationVector z.val)
  · intro x y h
    apply fourierLaplace_injective_strip hab
    intro s hs
    rw [← inner_eval hs, ← inner_eval hs]
    exact h ⟨s, hs⟩
  · intro z
    exact key z.val z.property

set_option maxHeartbeats 2000000 in
theorem Conjectures.Goldbach.BlueDyadicHypCTruncationOnTwoVectors : (by
  classical
  exact
    let alpha : ℕ → ℝ := fun N => 1 / Real.log N
    let beta : ℝ := 1 / 8
    let strip : ℕ → Set ℂ := fun N => {s | alpha N < s.re ∧ s.re < beta}
    let hardyWeight : ℕ → ℝ → ℝ := fun N τ =>
      Real.exp (2 * alpha N * τ) + Real.exp (2 * beta * τ)
    let measure : ℕ → MeasureTheory.Measure ℝ := fun N =>
      MeasureTheory.Measure.withDensity MeasureTheory.volume
        (fun τ => ENNReal.ofReal (hardyWeight N τ))
    let H : ℕ → Type := fun N => MeasureTheory.Lp ℂ 2 (measure N)
    let evalIntegrand : (N : ℕ) → H N → ℂ → ℝ → ℂ :=
      fun N v s τ => v τ * Complex.exp (s * τ)
    let eval : (N : ℕ) → H N → ℂ → ℂ := fun N v s =>
      (↑(Real.sqrt (2 * Real.pi)) : ℂ)⁻¹ * ∫ τ : ℝ, evalIntegrand N v s τ
    let twin : ℕ → ℝ := fun p =>
      if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let sigma : ℕ → ℝ := fun N => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2
    let diagonal : ℕ → ℂ → ℕ → ℂ := fun N w n =>
      if 0 < n ∧ Nat.Coprime n N then
        (↑(ArithmeticFunction.vonMangoldt n) : ℂ) ^ 2 / (n : ℂ) ^ (1 + w) else 0
    let euler : ℕ → ℂ → ℕ → ℂ := fun N w p =>
      if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then 1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2) else 1
    let gammaRatio : ℂ → ℂ := fun s =>
      Complex.Gamma ((3 / 2 - s) / 2) / Complex.Gamma ((3 / 2 + s) / 2)
    let logDeriv : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun _ _ χ s => deriv χ.LFunction (1 / 2 + s) / χ.LFunction (1 / 2 + s)
    let kernel : (N : ℕ) → [NeZero N] → ℂ → ℂ → ℂ := fun N _ s z =>
      let w := s + star z
      let P := (2 / (N.totient : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
          logDeriv N χ s * star (logDeriv N χ z)
      let M := (↑(sigma N) : ℂ) * ((Real.pi : ℂ) / N) ^ w *
        (∏' p : ℕ, euler N w p) * riemannZeta (1 - w) * gammaRatio s * gammaRatio (star z)
      (P - (∑' n : ℕ, diagonal N w n) - M) / ((1 + s) * (1 + star z))
    let realizes : (N : ℕ) → [NeZero N] → (H N →L[ℂ] H N) → Prop :=
      fun N _ T => ∀ s z : ℂ, s ∈ strip N → z ∈ strip N →
        Summable (fun n => ‖diagonal N (s + star z) n‖) ∧
        Multipliable (euler N (s + star z)) ∧
        (∀ χ : DirichletCharacter ℂ N, χ (-1) = -1 →
          χ.LFunction (1 / 2 + s) ≠ 0 ∧ χ.LFunction (1 / 2 + z) ≠ 0) ∧
        (∀ v : H N, MeasureTheory.Integrable (evalIntegrand N v s) ∧
          MeasureTheory.Integrable (evalIntegrand N v z)) ∧
        ∃ k : H N, (∀ v : H N, eval N v z = inner ℂ k v) ∧ eval N (T k) s = kernel N s z
    let X : ℕ → ℝ := fun N =>
      ((N : ℝ)^(max 1 ⌈100*Real.log (Real.log N)⌉₊ : ℕ))^2
    let taper : ℝ → ℕ → ℝ := fun X n =>
      if (n : ℝ) ≤ Real.sqrt X then 1
      else if (n : ℝ) ≤ X then Real.log (X / n) / Real.log (Real.sqrt X)
      else 0
    let gramColumn : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun N _ χ s =>
        ∑ n ∈ Finset.Icc 1 ⌊X N⌋₊,
          (↑(ArithmeticFunction.vonMangoldt n) : ℂ)*χ n*(n : ℂ)^(-(1/2+s))*
            (↑(taper (X N) n) : ℂ)
    let cutoffKernel : (N : ℕ) → [NeZero N] → ℂ → ℂ → ℂ := fun N _ s z =>
      let w := s + star z
      let P := (2 / (N.totient : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
          gramColumn N χ s * star (gramColumn N χ z)
      let diag := ∑ n ∈ Finset.Icc 1 ⌊X N⌋₊,
        (↑(taper (X N) n) : ℂ)^2 * diagonal N w n
      let M := (↑(sigma N) : ℂ) * ((Real.pi : ℂ) / N) ^ w *
        (∏' p : ℕ, euler N w p) * riemannZeta (1 - w) * gammaRatio s * gammaRatio (star z)
      (P - diag - M) / ((1 + s) * (1 + star z))
    let cutoffRealizes : (N : ℕ) → [NeZero N] → (H N →L[ℂ] H N) → Prop :=
      fun N _ T => ∀ s z : ℂ, s ∈ strip N → z ∈ strip N →
        Multipliable (euler N (s + star z)) ∧
        (∀ v : H N, MeasureTheory.Integrable (evalIntegrand N v s) ∧
          MeasureTheory.Integrable (evalIntegrand N v z)) ∧
        ∃ k : H N, (∀ v : H N, eval N v z = inner ℂ k v) ∧ eval N (T k) s = cutoffKernel N s z
    let y : ℝ → ℝ := fun u => 8 * (u - 1 / 2)
    let b : ℝ → ℝ := fun u => if |y u| < 1 then Real.exp (-1 / (1 - y u ^ 2)) else 0
    let bMass : ℝ := ∫ u : ℝ, b u ^ 2
    let mean : ℝ := (∫ u : ℝ, y u ^ 2 * b u ^ 2) / bMass
    let g : ℝ → ℝ := fun u => (y u ^ 2 - mean) * b u
    let gMass : ℝ := ∫ u : ℝ, g u ^ 2
    let f0 : ℝ → ℝ := fun u => b u / Real.sqrt bMass
    let f1 : ℝ → ℝ := fun u => g u / Real.sqrt gMass
    let D : (ℝ → ℝ) → ℝ → ℝ := fun f u => f u / 2 - u * deriv f u
    let U : ℝ := Real.exp 2 / (2 * Real.pi) *
      ((∫ u in Set.Ioi (0 : ℝ), D f0 u ^ 2) + ∫ u in Set.Ioi (0 : ℝ), D f1 u ^ 2)
    let riesz : (N : ℕ) → (ℝ → ℝ) → H N → Prop := fun N f v =>
      Filter.EventuallyEq (MeasureTheory.ae (measure N)) (fun τ : ℝ => v τ)
        (fun τ : ℝ =>
          let u := Real.exp (-τ) / N
          (↑(Real.sqrt u * D f u / (Real.sqrt (2 * Real.pi) * hardyWeight N τ)) : ℂ))

    Multipliable twin ∧ 0 < bMass ∧ 0 < gMass ∧ 0 < U ∧
      ∃ k₀ : ℕ, ∀ (N : ℕ) [NeZero N], (∃ k ≥ k₀, N = 2^k) →
        Real.exp 10 < (N : ℝ) → localGRH N →
        ∀ (T A : H N →L[ℂ] H N), realizes N T → cutoffRealizes N A →
          ∀ v0 v1 : H N, riesz N f0 v0 → riesz N f1 v1 →
            ‖T v0 - A v0‖ ≤ sigma N / (4*Real.sqrt (2*U)) ∧
            ‖T v1 - A v1‖ ≤ sigma N / (4*Real.sqrt (2*U))) := by
  classical
  intro alpha beta strip hardyWeight measure H evalIntegrand eval twin sigma localGRH
    diagonal euler gammaRatio logDeriv kernel realizes X taper gramColumn cutoffKernel
    cutoffRealizes y b bMass mean g gMass f0 f1 D U riesz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact GoldbachSpectral.twin_convergence.1
  · exact BPC.bMass_pos
  · exact BPC.gMass_pos
  · exact BPC.Uc_pos
  obtain ⟨K, hK, hcore⟩ := BPC.core
  obtain ⟨M, hM⟩ := small_log_error K BPC.Uc BPC.Uc_pos
  refine ⟨max M 1, ?_⟩
  intro N inst hdy big grh
  change ∀ T A : HardySpace (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta →L[ℂ]
      HardySpace (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta, _
  intro T A hT hA v0 v1 h0 h1
  obtain ⟨k, hk, hN⟩ := hdy
  have hkpos : 0 < k := by omega
  have evenN : Even N := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    refine ⟨2 ^ j, ?_⟩
    rw [hN, hj, pow_succ]
    omega
  have hMN : M ≤ N := by
    have hpow : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  let m := max 1 ⌈100 * Real.log (Real.log N)⌉₊
  have hm : 1 ≤ m := le_max_left ..
  have hlog : 10 < Real.log (N : ℝ) := by
    have hh := Real.log_lt_log (Real.exp_pos 10) big
    simpa only [Real.log_exp] using hh
  have hll : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos (by linarith)
  have h18 : 18 * Real.log (Real.log N) ≤ (m : ℝ) := by
    have hceil := Nat.le_ceil (100 * Real.log (Real.log (N : ℝ)))
    have hmax : (⌈100 * Real.log (Real.log N)⌉₊ : ℝ) ≤ m :=
      Nat.cast_le.mpr (le_max_right ..)
    linarith
  have ha : ConditionalGoldbach.alpha N < ConditionalGoldbach.beta :=
    (large_parameters big).2.2
  have ht : ∀ s z : ℂ, s ∈ ConditionalGoldbach.strip (ConditionalGoldbach.alpha N)
      ConditionalGoldbach.beta → z ∈ ConditionalGoldbach.strip (ConditionalGoldbach.alpha N)
      ConditionalGoldbach.beta →
      ∃ q : HardySpace (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta,
        (∀ v, fourierLaplace v z = inner ℂ q v) ∧
          fourierLaplace (T q) s = BPC.fullKernel N s z := by
    intro s z hs hz
    exact (hT s z hs hz).2.2.2.2
  have tkey : ∀ z ∈ ConditionalGoldbach.strip (ConditionalGoldbach.alpha N)
      ConditionalGoldbach.beta,
      T (evaluationVector z) = residualOperator ha N (evaluationVector z) := by
    intro z hz
    apply fourierLaplace_injective_strip ha
    intro s hs
    obtain ⟨q, hq, hval⟩ := ht s z hs hz
    have hqz : q = evaluationVector z := by
      apply ext_inner_right ℂ
      intro v
      exact (hq v).symm.trans (inner_eval hz v).symm
    rw [hqz] at hval
    rw [hval, BPC.fullKernel_eq,
      proposition_5_4_kernel_pairing N evenN big grh ha s z hs hz]
    exact (evaluationVector_spec hs _).symm
  have teq := hardy_operator_ext ha T (residualOperator ha N) tkey
  have tsa : IsSelfAdjoint T := by
    rw [teq]
    exact (proposition_5_3 N evenN big grh ha).2.2.2.1
  obtain ⟨S, hS, hSsa, hrest⟩ := hcore N evenN big grh m hm h18
  have akey : ∀ z ∈ ConditionalGoldbach.strip (ConditionalGoldbach.alpha N)
      ConditionalGoldbach.beta, A (evaluationVector z) = S (evaluationVector z) := by
    intro z hz
    apply fourierLaplace_injective_strip ha
    intro s hs
    obtain ⟨q, hq, hval⟩ := (hA s z hs hz).2.2
    have hqz : q = evaluationVector z := by
      apply ext_inner_right ℂ
      intro v
      exact (hq v).symm.trans (inner_eval hz v).symm
    rw [hqz] at hval
    exact hval.trans (hS s z hs hz).symm
  have aeq := hardy_operator_ext ha A S akey
  have herr := hrest T ht tsa v0 v1 h0 h1
  rw [← aeq] at herr
  change ‖T v0 - A v0‖ + ‖T v1 - A v1‖ ≤ K / (Real.log (N : ℝ)) ^ 16 at herr
  have hsigma : 1 ≤ sigma N := GoldbachSpectral.singular_lower N
  have hbudget : K / (Real.log (N : ℝ)) ^ 16 ≤ sigma N / (4 * Real.sqrt (2 * U)) :=
    (hM N hMN).trans (div_le_div_of_nonneg_right hsigma (by positivity))
  exact ⟨(le_add_of_nonneg_right (norm_nonneg (T v1 - A v1))).trans (herr.trans hbudget),
    (le_add_of_nonneg_left (norm_nonneg (T v0 - A v0))).trans (herr.trans hbudget)⟩
