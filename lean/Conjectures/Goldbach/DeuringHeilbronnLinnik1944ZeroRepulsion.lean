import Mathlib
import Conjectures.Goldbach.FrontierNoSiegelZero

/- Character conversion adapted from Siegel1935L1ChiLowerBound.lean and the Abel
summation argument from FrontierNoSiegelZero.lean in goldbach-proofs, Apache 2.0. -/
namespace PageProof
open Filter Topology Complex Finset MeasureTheory Set Asymptotics GoldbachGrhGrowth
open scoped Topology
noncomputable section
private lemma chi_add_mul_period {q : ℕ} {χ : ℕ → ℝ}
    (hper : ∀ n : ℕ, χ (n + q) = χ n) :
    ∀ k r : ℕ, χ (r + q * k) = χ r := by
  intro k
  induction k with
  | zero => intro r; simp
  | succ k ih =>
      intro r
      have h1 : r + q * (k + 1) = (r + q * k) + q := by ring
      rw [h1, hper, ih]

private lemma chi_mod_eq {q : ℕ} {χ : ℕ → ℝ}
    (hper : ∀ n : ℕ, χ (n + q) = χ n) (n : ℕ) :
    χ (n % q) = χ n := by
  have hdiv : n % q + q * (n / q) = n := Nat.mod_add_div n q
  rw [← chi_add_mul_period hper (n / q) (n % q), hdiv]

private lemma chi_abs_le_one {q : ℕ} {χ : ℕ → ℝ}
    (hpm : ∀ n : ℕ, Nat.Coprime n q → χ n = 1 ∨ χ n = -1)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) (n : ℕ) :
    |χ n| ≤ 1 := by
  by_cases h : Nat.Coprime n q
  · rcases hpm n h with hval | hval <;> simp [hval]
  · simp [hzero n h]

private noncomputable def toDirichletChar {q : ℕ} (hq : 3 ≤ q) {χ : ℕ → ℝ}
    (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) :
    DirichletCharacter ℂ q where
  toFun x := (χ x.val : ℂ)
  map_one' := by
    have : Fact (1 < q) := ⟨by omega⟩
    rw [ZMod.val_one, h1, Complex.ofReal_one]
  map_mul' x y := by
    have : NeZero q := ⟨by omega⟩
    rw [ZMod.val_mul, chi_mod_eq hper, hmul, Complex.ofReal_mul]
  map_nonunit' x hx := by
    have : NeZero q := ⟨by omega⟩
    have hnc : ¬Nat.Coprime x.val q := by
      intro hc
      apply hx
      have hiu : IsUnit ((x.val : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime x.val q).mpr hc
      simpa [ZMod.natCast_zmod_val] using hiu
    rw [hzero x.val hnc, Complex.ofReal_zero]

private lemma toDirichletChar_natCast {q : ℕ} (hq : 3 ≤ q) {χ : ℕ → ℝ}
    (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) (n : ℕ) :
    toDirichletChar hq h1 hmul hper hzero (n : ZMod q) = (χ n : ℂ) := by
  have : NeZero q := ⟨by omega⟩
  change (χ ((n : ZMod q).val) : ℂ) = (χ n : ℂ)
  rw [ZMod.val_natCast, chi_mod_eq hper]

private lemma toDirichletChar_ne_one {q : ℕ} (hq : 3 ≤ q) {χ : ℕ → ℝ}
    (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0)
    (hneg : ∃ n : ℕ, Nat.Coprime n q ∧ χ n = -1) :
    toDirichletChar hq h1 hmul hper hzero ≠ 1 := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨n, hnc, hn⟩ := hneg
  intro heq
  have hval := congrArg (fun f : DirichletCharacter ℂ q => f (n : ZMod q)) heq
  rw [toDirichletChar_natCast hq h1 hmul hper hzero n, hn] at hval
  have hiu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hnc
  have hone : (1 : DirichletCharacter ℂ q) (n : ZMod q) = 1 := MulChar.one_apply hiu
  rw [hone] at hval
  norm_num at hval

private lemma toDirichletChar_sq_eq_one {q : ℕ} (hq : 3 ≤ q) {χ : ℕ → ℝ}
    (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hpm : ∀ n : ℕ, Nat.Coprime n q → χ n = 1 ∨ χ n = -1)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) :
    (toDirichletChar hq h1 hmul hper hzero) ^ 2 = 1 := by
  have : NeZero q := ⟨by omega⟩
  ext x
  rw [sq, MulChar.mul_apply, MulChar.one_apply x.isUnit]
  have hc : Nat.Coprime (x : ZMod q).val q := by
    have hiu : IsUnit ((((x : ZMod q).val : ℕ) : ZMod q)) := by
      simp
    exact (ZMod.isUnit_iff_coprime _ q).mp hiu
  change (χ (x : ZMod q).val : ℂ) * (χ (x : ZMod q).val : ℂ) = 1
  rcases hpm (x : ZMod q).val hc with h | h <;> simp [h]


private def seriesCoefficient {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if n = 0 then 0 else χ (n : ZMod q)


private theorem sum_seriesCoefficient_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    (∑ k ∈ Finset.Icc 0 n, seriesCoefficient χ k) = charPartialSum χ n := by
  rw [← Nat.range_succ_eq_Icc_zero, Finset.sum_range_succ']
  simp [seriesCoefficient, charPartialSum]
private theorem abel {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 0 n, ((k : ℂ) ^ (-s)) * seriesCoefficient χ k) atTop (𝓝 (χ.LFunction s)) := by
  let f : ℝ → ℂ := fun x => (x : ℂ) ^ (-s)
  have hs0 : s ≠ 0 := by
    intro h
    norm_num [h] at hs
  have hDiff : ∀ x ∈ Ici (1 : ℝ), DifferentiableAt ℝ f x := by
    intro x hx
    exact (hasDerivAt_ofReal_cpow_const (zero_lt_one.trans_le (Set.mem_Ici.mp hx)).ne'
      (neg_ne_zero.mpr hs0)).differentiableAt
  have hDerivLoc : LocallyIntegrableOn (deriv f) (Ici (1 : ℝ)) := by
    have hNeg : (-s).re < 0 := by rw [neg_re]; linarith
    refine ((integrableOn_Ioi_deriv_ofReal_cpow (t := (1 / 2 : ℝ)) (by norm_num) hNeg).mono_set
      (fun x hx => ?_)).locallyIntegrableOn
    exact (by norm_num : (1 / 2 : ℝ) < 1).trans_le (Set.mem_Ici.mp hx)

  have hm : charMean χ = 0 := by classical simp [charMean_eq, hn]
  have hb (n : ℕ) : ‖charPartialSum χ n‖ ≤ 2 * (q : ℝ) := by
    simpa [integerRemainder, hm] using norm_integerRemainder_le χ n
  have hp := (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
  have hBoundary : Tendsto (fun n : ℕ => f n * ∑ k ∈ Finset.Icc 0 n, seriesCoefficient χ k)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
      simp only [f, norm_mul, Complex.ofReal_natCast, norm_natCast_cpow_of_pos hn', neg_re,
        sum_seriesCoefficient_eq]
      exact mul_le_mul_of_nonneg_left (hb n) (Real.rpow_nonneg n.cast_nonneg _)
    · simpa using hp.mul_const (2*(q:ℝ))
  have hDom : (fun x : ℝ => ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, seriesCoefficient χ k) =O[atTop]
      (fun _ : ℝ => (1 : ℝ)) := by
    apply IsBigO.of_bound (2*(q:ℝ))
    exact .of_forall fun x => by simpa [sum_seriesCoefficient_eq] using hb ⌊x⌋₊
  have hd := (isBigO_deriv_ofReal_cpow_const_atTop (-s)).mul hDom
  have hd' : (fun x : ℝ => deriv f x * ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, seriesCoefficient χ k)
      =O[atTop] (fun x : ℝ => x ^ (-s.re - 1)) := by simpa [f,neg_re] using hd
  have hi : IntegrableAtFilter (fun x : ℝ => x ^ (-s.re - 1)) atTop :=
    ⟨Ioi (1 : ℝ), Ioi_mem_atTop _, integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one⟩
  have H := tendsto_sum_mul_atTop_nhds_one_sub_integral₀ (seriesCoefficient χ)
    (by simp [seriesCoefficient]) hDiff hDerivLoc hBoundary hd' hi
  convert H using 2
  rw [LFunction_eq_remainderMellin χ hn hs, remainderMellin_eq_integral]
  simp only [hm,mul_zero,sub_zero,zero_sub]
  rw [← integral_const_mul, ← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : x ≠ 0 := (zero_lt_one.trans hx).ne'
  simp only [f,deriv_ofReal_cpow_const (-s) hx',sum_seriesCoefficient_eq]
  ring
end
end PageProof
theorem Conjectures.Goldbach.DeuringHeilbronnLinnik1944ZeroRepulsion : (letI := Classical.propDecidable;
∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧
  ∀ q1 q2 : ℕ, 3 ≤ q1 → 3 ≤ q2 →
    ∀ χ1 : ℕ → ℝ, ∀ χ2 : ℕ → ℂ,
      χ1 1 = 1 → (∀ m n : ℕ, χ1 (m * n) = χ1 m * χ1 n) →
      (∀ n : ℕ, χ1 (n + q1) = χ1 n) →
      (∀ n : ℕ, Nat.Coprime n q1 → χ1 n = 1 ∨ χ1 n = -1) →
      (∀ n : ℕ, ¬Nat.Coprime n q1 → χ1 n = 0) →
      (∃ n : ℕ, Nat.Coprime n q1 ∧ χ1 n = -1) →
      χ2 1 = 1 → (∀ m n : ℕ, χ2 (m * n) = χ2 m * χ2 n) →
      (∀ n : ℕ, χ2 (n + q2) = χ2 n) →
      (∀ n : ℕ, Nat.Coprime n q2 → ‖χ2 n‖ = 1) →
      (∀ n : ℕ, ¬Nat.Coprime n q2 → χ2 n = 0) →
      Finset.sum (Finset.Icc 1 q2) χ2 = 0 →
      ∀ β1 : ℝ, (1 : ℝ) / 2 < β1 → β1 < 1 →
        Filter.Tendsto (fun N : ℕ => Finset.sum (Finset.Icc 1 N) (fun n : ℕ => χ1 n / ((n : ℝ) ^ β1)))
          Filter.atTop (nhds 0) →
        ∀ s : ℂ, (1 : ℝ) / 2 < s.re → s.re < 1 → s ≠ (β1 : ℂ) →
          (1 - β1) * Real.log ((q1 * q2 : ℝ) * (|s.im| + 2)) < c2 →
          Filter.Tendsto (fun N : ℕ => Finset.sum (Finset.Icc 1 N) (fun n : ℕ => χ2 n * ((n : ℂ) ^ (-s))))
            Filter.atTop (nhds 0) →
          s.re ≤ 1 - c1 * Real.log (c2 / ((1 - β1) * Real.log ((q1 * q2 : ℝ) * (|s.im| + 2)))) /
            Real.log ((q1 * q2 : ℝ) * (|s.im| + 2))) := by
  classical
  obtain ⟨u,hu,H⟩ := Conjectures.Goldbach.FrontierNoSiegelZero
  refine ⟨1,u,by norm_num,hu,?_⟩
  intro q1 q2 hq hq2 χ χ2 h1 hm hp hpm hz hneg _ _ _ _ _ _ β hb0 hhi hlim s _ _ _ hnear _
  exfalso
  let _ : NeZero q1 := ⟨by omega⟩
  let ψ := PageProof.toDirichletChar hq h1 hm hp hz
  have hψ : ψ ≠ 1 := PageProof.toDirichletChar_ne_one hq h1 hm hp hz hneg
  have hsq : ψ ^ 2 = 1 := PageProof.toDirichletChar_sq_eq_one hq h1 hm hp hpm hz
  have hq' : (3:ℝ) ≤ q1 := by exact_mod_cast hq
  have hq2' : (3:ℝ) ≤ q2 := by exact_mod_cast hq2
  have hsize : (q1:ℝ)+2 ≤ (q1:ℝ)*q2*(|s.im|+2) := by
    have hh : (q1:ℝ)*q2 ≥ (q1:ℝ)*3 := by gcongr
    nlinarith [mul_nonneg (show 0 ≤ (q1:ℝ)*q2 by positivity) (abs_nonneg s.im)]
  have hlog := Real.log_le_log (show 0 < (q1:ℝ)+2 by positivity) hsize
  have hpos : 0 < Real.log ((q1:ℝ)+2) := Real.log_pos (by linarith)
  have hgap : 1-β < u / Real.log ((q1:ℝ)+2) :=
    (lt_div_iff₀ hpos).mpr ((mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ 1-β)).trans_lt hnear)
  have hb : 0 < β := by linarith
  apply H q1 ψ β hsq (by linarith) hhi
  have ha := PageProof.abel ψ hψ (s := (β : ℂ)) (by simpa using hb)
  have hzero := Complex.continuous_ofReal.continuousAt.tendsto.comp hlim
  apply tendsto_nhds_unique ha
  convert hzero using 1
  · ext N
    change _ = ((∑ n ∈ Finset.Icc 1 N, χ n / (n:ℝ)^β : ℝ) : ℂ)
    rw [Complex.ofReal_sum]
    apply Finset.sum_subset_zero_on_sdiff (s₁ := Finset.Icc 1 N) (s₂ := Finset.Icc 0 N) _ _ _ |>.symm
    · exact Finset.Icc_subset_Icc_left (by omega)
    · intro n hn
      have hn0 : n = 0 := by simp only [Finset.mem_sdiff, Finset.mem_Icc] at hn; omega
      simp [hn0,PageProof.seriesCoefficient]
    · intro n hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp only [PageProof.seriesCoefficient,ite_eq_right hn0,ψ,PageProof.toDirichletChar_natCast,
        Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_cpow n.cast_nonneg,Complex.ofReal_natCast,
        Complex.cpow_neg,div_eq_mul_inv,mul_comm]
