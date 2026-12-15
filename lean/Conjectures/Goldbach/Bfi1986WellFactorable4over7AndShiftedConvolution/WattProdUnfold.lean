import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WattProdCore

/-!
Layer 3 (Extension 1b): Exact signed Kloosterman unfolding of `R15Spec.cost (d_s * q')`
for `prodCoeff d_s Φ W F M` via `R13Mass.cuspPoincareSeries_pair_geometric` and `(u, ξ)`
change of variables.
-/

noncomputable section

namespace Bfi47Spec.Watt

open Finset Filter MeasureTheory Set Real
open scoped UpperHalfPlane ComplexConjugate BigOperators ContDiff Topology

open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Bfi47Spec.Exc
open Bfi47Spec.Sparse
open Bfi47Spec.Weighted

/-! ### 4. Exact signed Kloosterman unfolding of `R15Spec.cost (d_s * q')` -/

/-- Exact `c`-cutoff constant for `R15Spec.cost` unfolding: `C₀_factor = 8 * π * exp 8 / small`. -/
def prodC0Const : ℝ := 8 * Real.pi * Real.exp 8 / R15Spec.small

theorem prodC0Const_pos : 0 < prodC0Const := by
  have := R15Spec.small_pos; unfold prodC0Const; positivity

/-- Exact `ξ`-box radius `C_ξ = (16 / 3) * exp 8`. -/
def prodXiMax : ℝ := 16 / 3 * Real.exp 8

theorem prodXiMax_pos : 0 < prodXiMax := by unfold prodXiMax; positivity

/-- Exact lower cutoff `r_min² = (1 / 400) * exp (-16)` for `ξ² + (α u)²`. -/
def prodRsqMin : ℝ := 1 / 400 * Real.exp (-16)

theorem prodRsqMin_pos : 0 < prodRsqMin := by unfold prodRsqMin; positivity

/-- Exact single-`(q', c, u, ξ)` off-diagonal integrand arising from `cuspPoincareSeries_pair_geometric`
after the change of variables `y = u / (2 π d_s F M)` and `x = ξ / (c d_s Q')`. -/
def prodOffIntegrand (d_s q' c : ℕ) [NeZero (c * d_s * q')] (ε : ℤ)
    (F M Q' d : ℝ) (Φ W : ℝ → ℂ) (u ξ : ℝ) : ℂ :=
  let α : ℝ := (c : ℝ) * Q' / (2 * Real.pi * F * M)
  let τ : ℝ := (q' : ℝ) / Q'
  let Rsq : ℝ := ξ ^ 2 + (α * u) ^ 2
  if prodRsqMin ≤ Rsq then
    ((((c : ℝ) * (d_s : ℝ) * Q')⁻¹ * u⁻¹ * (τ * Real.sqrt Rsq)⁻¹ : ℝ) : ℂ) *
      ∑ f₁ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          conj (Φ (f₁ : ℝ)) * conj (W (m₁ : ℝ)) * Φ (f₂ : ℝ) * W (m₂ : ℝ) *
          R15Spec.profile 0 d (u * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M)) *
          R15Spec.profile 0 d (u * (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / τ ^ 2) / Rsq) *
          Complex.exp (2 * ↑Real.pi * Complex.I *
            (((ε : ℝ) * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) * ξ : ℝ) : ℂ)) *
          Complex.exp (2 * ↑Real.pi * Complex.I *
            (((ε : ℝ) * ((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) * (ξ / (τ ^ 2 * Rsq)) : ℝ) : ℂ)) *
          kloostermanSum (c * d_s * q')
            ((-(ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
            ((-(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
  else 0

private theorem kloostermanSum_eq_of_eq {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ = q₂) (a b : ℤ) :
    kloostermanSum q₁ (a : ZMod q₁) (b : ZMod q₁) = kloostermanSum q₂ (a : ZMod q₂) (b : ZMod q₂) := by
  subst h; rfl

private theorem phase_eq_1 {d_s f₁ m₁ c : ℕ} {ε : ℤ} {F M Q' ξ : ℝ}
    (hd_s : 0 < (d_s : ℝ)) (hF : 0 < F) (hM : 0 < M) (hc : 0 < (c : ℝ)) (hQ' : 0 < Q') :
    cuspPhase (ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ * ξ) =
      Complex.exp (2 * ↑Real.pi * Complex.I *
        (((ε : ℝ) * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) * ξ : ℝ) : ℂ)) := by
  unfold cuspPhase; congr 1
  have hreal : ((ε * ((d_s * f₁ * m₁ : ℕ) : ℤ) : ℤ) : ℝ) * (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ * ξ) =
      (ε : ℝ) * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) * ξ := by
    push_cast; field_simp [hd_s.ne', hF.ne', hM.ne', hc.ne', hQ'.ne']
  have hc' := congrArg (fun r : ℝ => (2 * ↑Real.pi * Complex.I : ℂ) * (r : ℂ)) hreal
  simpa [Complex.ofReal_mul, mul_assoc] using hc'

private theorem phase_eq_2 {d_s f₂ m₂ c : ℕ} {ε : ℤ} {F M Q' τ Rsq ξ : ℝ}
    (hd_s : 0 < (d_s : ℝ)) (hF : 0 < F) (hM : 0 < M) (hc : 0 < (c : ℝ)) (hQ' : 0 < Q')
    (hτ : 0 < τ) (hRsq : 0 < Rsq) :
    cuspPhase (ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) ((((c : ℝ) * (d_s : ℝ) * Q')⁻¹ * ξ) / (τ ^ 2 * Rsq)) =
      Complex.exp (2 * ↑Real.pi * Complex.I *
        (((ε : ℝ) * ((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) * (ξ / (τ ^ 2 * Rsq)) : ℝ) : ℂ)) := by
  unfold cuspPhase; congr 1
  have hreal : ((ε * ((d_s * f₂ * m₂ : ℕ) : ℤ) : ℤ) : ℝ) * (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ * ξ / (τ ^ 2 * Rsq)) =
      (ε : ℝ) * ((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) * (ξ / (τ ^ 2 * Rsq)) := by
    push_cast; field_simp [hd_s.ne', hF.ne', hM.ne', hc.ne', hQ'.ne', hτ.ne', hRsq.ne']
  have hc' := congrArg (fun r : ℝ => (2 * ↑Real.pi * Complex.I : ℂ) * (r : ℂ)) hreal
  simpa [Complex.ofReal_mul, mul_assoc] using hc'

private theorem jac_eq {Cy Cx u τ Rsq : ℝ}
    (hCy : 0 < Cy) (hCx : 0 < Cx) (hu : 0 < u) (hτ : 0 < τ) (hRsq : 0 < Rsq) :
    ((Cy⁻¹ : ℝ) : ℂ) * (((Cy⁻¹ * u) ^ 2)⁻¹ : ℂ) * (Real.sqrt (Cy⁻¹ * u) : ℂ) *
      ((Cx⁻¹ : ℝ) : ℂ) * (Real.sqrt ((Cy⁻¹ * u) / (τ ^ 2 * Rsq)) : ℂ) =
    ((Cx⁻¹ * u⁻¹ * (τ * Real.sqrt Rsq)⁻¹ : ℝ) : ℂ) := by
  have h1 : Real.sqrt (Cy⁻¹ * u) * Real.sqrt ((Cy⁻¹ * u) / (τ ^ 2 * Rsq)) =
      (Cy⁻¹ * u) / (τ * Real.sqrt Rsq) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg τ), Real.sqrt_sq hτ.le,
      mul_div_assoc', ← sq (Real.sqrt (Cy⁻¹ * u)), Real.sq_sqrt (by positivity)]
  have hreal :
      Cy⁻¹ * ((Cy⁻¹ * u) ^ 2)⁻¹ * Real.sqrt (Cy⁻¹ * u) * Cx⁻¹ *
        Real.sqrt ((Cy⁻¹ * u) / (τ ^ 2 * Rsq)) =
      Cx⁻¹ * u⁻¹ * (τ * Real.sqrt Rsq)⁻¹ := by
    calc
      Cy⁻¹ * ((Cy⁻¹ * u) ^ 2)⁻¹ * Real.sqrt (Cy⁻¹ * u) * Cx⁻¹ *
          Real.sqrt ((Cy⁻¹ * u) / (τ ^ 2 * Rsq))
          = Cy⁻¹ * ((Cy⁻¹ * u) ^ 2)⁻¹ * Cx⁻¹ *
              (Real.sqrt (Cy⁻¹ * u) * Real.sqrt ((Cy⁻¹ * u) / (τ ^ 2 * Rsq))) := by ring
      _ = Cy⁻¹ * ((Cy⁻¹ * u) ^ 2)⁻¹ * Cx⁻¹ * ((Cy⁻¹ * u) / (τ * Real.sqrt Rsq)) := by rw [h1]
      _ = Cx⁻¹ * u⁻¹ * (τ * Real.sqrt Rsq)⁻¹ := by
            field_simp [hCy.ne', hu.ne', hCx.ne', hτ.ne', (Real.sqrt_pos.mpr hRsq).ne']
  have hcast := congrArg (fun r : ℝ => (r : ℂ)) hreal
  simpa [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow] using hcast

private theorem star_kloostermanSum (q : ℕ) [NeZero q] (m n : ℤ) :
    star (kloostermanSum q (m : ZMod q) (n : ZMod q)) =
      kloostermanSum q ((-m : ℤ) : ZMod q) ((-n : ℤ) : ZMod q) := by
  unfold kloostermanSum
  rw [star_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : (m : ZMod q) * (u : ZMod q) + (n : ZMod q) * (↑u⁻¹ : ZMod q) =
      ((m * ((u : ZMod q).val : ℤ) + n * ((↑u⁻¹ : ZMod q).val : ℤ) : ℤ) : ZMod q) := by
    push_cast; simp only [ZMod.natCast_zmod_val]
  have h2 : ((-m : ℤ) : ZMod q) * (u : ZMod q) + ((-n : ℤ) : ZMod q) * (↑u⁻¹ : ZMod q) =
      ((-(m * ((u : ZMod q).val : ℤ) + n * ((↑u⁻¹ : ZMod q).val : ℤ)) : ℤ) : ZMod q) := by
    push_cast; simp only [ZMod.natCast_zmod_val]; ring
  rw [h1, h2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  change (starRingEnd ℂ) (Complex.exp _) = Complex.exp _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    map_natCast, Int.cast_neg]
  ring

private theorem star_profile_zero (d x : ℝ) :
    star (R15Spec.profile 0 d x) = R15Spec.profile 0 d x := by
  unfold R15Spec.profile
  split_ifs
  · simp [spectralPhase]
  · simp

private theorem star_cuspPhase (m : ℤ) (x : ℝ) :
    star (cuspPhase m x) = cuspPhase (-m) x := by
  unfold cuspPhase
  change (starRingEnd ℂ) (Complex.exp _) = Complex.exp _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast, Int.cast_neg]
  ring

private theorem diag_profile_integral_le {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : 0 < n) :
    (∫ y in Set.Ioi (0 : ℝ), (y ^ 2)⁻¹ *
      ‖scaledPoincareProfile (2 * Real.pi * (n : ℝ)) (R15Spec.profile 0 d) y‖ ^ 2) ≤ 16 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set M := 2 * Real.pi * (n : ℝ)
  have hM : 0 < M := by unfold M; positivity
  set a := d * Real.exp (-8) / M
  set b := d * Real.exp 8 / M
  have ha : 0 < a := by unfold a; positivity
  have hab : a ≤ b := by
    unfold a b
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) hd.le) hM.le
  have hsupp : ∀ y ∈ Set.Ioi (0 : ℝ), y ∉ Set.Icc a b →
      (y ^ 2)⁻¹ * ‖scaledPoincareProfile M (R15Spec.profile 0 d) y‖ ^ 2 = 0 := by
    intro y _ hnot
    have h0 : scaledPoincareProfile M (R15Spec.profile 0 d) y = 0 :=
      scale_support hM (R15Spec.profile_support 0 hd) y hnot
    rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero]
  have hsub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun y hy => ha.trans_le hy.1
  have heq :
      (∫ y in Set.Ioi (0 : ℝ), (y ^ 2)⁻¹ * ‖scaledPoincareProfile M (R15Spec.profile 0 d) y‖ ^ 2) =
      ∫ y in Set.Icc a b, (y ^ 2)⁻¹ * ‖scaledPoincareProfile M (R15Spec.profile 0 d) y‖ ^ 2 := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy2 : y ∈ Set.Icc a b
    · rw [Set.indicator_of_mem (hsub hy2), Set.indicator_of_mem hy2]
    · rw [Set.indicator_of_notMem hy2]
      by_cases hy1 : y ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hy1, hsupp y hy1 hy2]
      · rw [Set.indicator_of_notMem hy1]
  rw [heq]
  have hcont_lhs : ContinuousOn (fun y => (y ^ 2)⁻¹ * ‖scaledPoincareProfile M (R15Spec.profile 0 d) y‖ ^ 2)
      (Set.Icc a b) := by
    have hsc : Continuous (scaledPoincareProfile M (R15Spec.profile 0 d)) :=
      scale_continuous M (R15Spec.profile_smooth 0 hd).continuous
    have hinv : ContinuousOn (fun y : ℝ => (y ^ 2)⁻¹) (Set.Icc a b) :=
      (continuousOn_id.pow 2).inv₀ fun y hy => pow_ne_zero 2 (ha.trans_le hy.1).ne'
    exact hinv.mul (hsc.continuousOn.norm.pow 2)
  have hcont_rhs : ContinuousOn (fun y : ℝ => y⁻¹) (Set.Icc a b) :=
    continuousOn_id.inv₀ fun y hy => (ha.trans_le hy.1).ne'
  have hmono :
      (∫ y in Set.Icc a b, (y ^ 2)⁻¹ * ‖scaledPoincareProfile M (R15Spec.profile 0 d) y‖ ^ 2) ≤
        ∫ y in Set.Icc a b, y⁻¹ := by
    refine integral_mono_ae hcont_lhs.integrableOn_Icc hcont_rhs.integrableOn_Icc ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hypos : 0 < y := ha.trans_le hy.1
    unfold scaledPoincareProfile
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg y), Real.sq_sqrt hypos.le]
    have h1 : ‖R15Spec.profile 0 d (M * y)‖ ^ 2 ≤ 1 := by
      have := R15Gram.profile_bound 0 d (M * y)
      exact (pow_le_pow_left₀ (norm_nonneg _) this 2).trans_eq (one_pow 2)
    calc
      (y ^ 2)⁻¹ * (y * ‖R15Spec.profile 0 d (M * y)‖ ^ 2) ≤ (y ^ 2)⁻¹ * (y * 1) := by gcongr
      _ = y⁻¹ := by field_simp [hypos.ne']
  refine hmono.trans ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (ha.trans_le hab)]
  have hba : b / a = Real.exp 16 := by
    unfold a b
    rw [show (16 : ℝ) = 8 - (-8) by norm_num, Real.exp_sub]
    field_simp [hd.ne', hM.ne', (Real.exp_pos (-8)).ne']
  rw [hba, Real.log_exp]

set_option maxHeartbeats 800000 in
/-- Exact signed Kloosterman unfolding of `R15Spec.cost (d_s * q') ε (R15Spec.profile 0 d) S (conj ∘ prodCoeff)`.
Expresses the real cost as `diagTerm + offTerm` with `diagTerm ≤ 16 * coeffSq S (prodCoeff ...)` and
`offTerm` given by the finite `c ∈ Icc 1 C₀` sum of the `(u, ξ)`-integral over the fixed compact box
`[d / 4 * e⁻⁸, 4 d e⁸] × [-prodXiMax, prodXiMax]`. -/
theorem cost_prodCoeff_unfold {d_s q' : ℕ} {ε : ℤ} {F M Q' d : ℝ}
    (hd_s : 1 ≤ d_s) (hq' : 1 ≤ q') (hε : |ε| = 1)
    (hF : 1 ≤ F) (hM : 1 ≤ M) (hQ' : 0 < Q') (hd : 0 < d)
    (hq'_lo : 3 / 4 * Q' ≤ (q' : ℝ)) (hq'_hi : (q' : ℝ) ≤ 5 * Q')
    {Φ W : ℝ → ℂ}
    (hΦ_supp : ∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0)
    (hW_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) :
    let S := Finset.Icc 1 ⌊4 * (d_s : ℝ) * F * M⌋₊
    let N := d_s * q'
    let C₀ := ⌊16 * Real.pi * Real.exp 8 * ((F * M) / (d * Q'))⌋₊
    let u_lo := d / 4 * Real.exp (-8)
    let u_hi := 4 * d * Real.exp 8
    ∃ diagTerm : ℝ, diagTerm ≤ 16 * coeffSq S (prodCoeff d_s Φ W F M) ∧
      ((R15Spec.cost N ε (R15Spec.profile 0 d) S (fun n => conj (prodCoeff d_s Φ W F M n)) : ℝ) : ℂ) =
        (diagTerm : ℂ) +
          ∑ c ∈ Finset.Icc 1 C₀,
            if hc : c * d_s * q' ≠ 0 then
              haveI : NeZero (c * d_s * q') := ⟨hc⟩
              ∫ u in Set.Icc u_lo u_hi, ∫ ξ in Set.Icc (-prodXiMax) prodXiMax,
                prodOffIntegrand d_s q' c ε F M Q' d Φ W u ξ
            else 0 := by
  intro S N C₀ u_lo u_hi
  have hd_pos : 0 < d_s := Nat.lt_of_lt_of_le Nat.zero_lt_one hd_s
  have hq'_pos : 0 < q' := Nat.lt_of_lt_of_le Nat.zero_lt_one hq'
  have hN_pos : 0 < N := Nat.mul_pos hd_pos hq'_pos
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hε0 : ε ≠ 0 := by intro h; simp [h] at hε
  have hF_pos : 0 < F := by linarith
  have hM_pos : 0 < M := by linarith
  have hd_sR : (0 : ℝ) < (d_s : ℝ) := by exact_mod_cast hd_pos
  have hq'R : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pos
  have hFM_pos : 0 < (d_s : ℝ) * F * M := by positivity
  set c_p : ℕ → ℂ := prodCoeff d_s Φ W F M
  set F_p : ℝ → ℂ := R15Spec.profile 0 d
  let V (n : ℕ) : ℝ → ℂ := scaledPoincareProfile (2 * Real.pi * (n : ℝ)) F_p
  have hF_cont : Continuous F_p := (R15Spec.profile_smooth 0 hd).continuous
  have hF_supp : ∀ x ∉ Set.Icc (d * Real.exp (-8)) (d * Real.exp 8), F_p x = 0 :=
    R15Spec.profile_support 0 hd
  -- Step 1: Expand `R15Spec.cost` into pairwise `gamma0FundamentalDomain N` inner products.
  have hseed_lp (n : ℕ) (hn : n ∈ S) : MemLp (R15Spec.seed N ε F_p n) 2 (levelMeasure N) :=
    R15Spec.seed_memLp hF_cont (by positivity) hF_supp (Finset.mem_Icc.mp hn).1
  have hpair_int (n₁ n₂ : ℕ) (hn₁ : n₁ ∈ S) (hn₂ : n₂ ∈ S) :
      Integrable (fun z => (conj (c_p n₁) * R15Spec.seed N ε F_p n₁ z) *
          star (conj (c_p n₂) * R15Spec.seed N ε F_p n₂ z)) (levelMeasure N) := by
    have h1 : MemLp (fun z => conj (c_p n₁) * R15Spec.seed N ε F_p n₁ z) 2 (levelMeasure N) :=
      (hseed_lp n₁ hn₁).const_mul _
    have h2 : MemLp (fun z => star (conj (c_p n₂) * R15Spec.seed N ε F_p n₂ z)) 2 (levelMeasure N) :=
      ((hseed_lp n₂ hn₂).const_mul _).star
    exact h1.integrable_mul h2
  have hcost_expand :
      ((R15Spec.cost N ε F_p S (fun n => conj (c_p n)) : ℝ) : ℂ) =
        ∑ n₁ ∈ S, ∑ n₂ ∈ S, conj (c_p n₁) * c_p n₂ *
          ∫ z in gamma0FundamentalDomain N, R15Spec.seed N ε F_p n₁ z * star (R15Spec.seed N ε F_p n₂ z) := by
    unfold R15Spec.cost
    rw [← Complex.ofRealCLM_apply, ← ContinuousLinearMap.integral_comp_comm _]
    · have hpt (z : ℍ) :
          (Complex.ofRealCLM (‖∑ n ∈ S, conj (c_p n) * R15Spec.seed N ε F_p n z‖ ^ 2) : ℂ) =
            ∑ n₁ ∈ S, ∑ n₂ ∈ S,
              (conj (c_p n₁) * R15Spec.seed N ε F_p n₁ z) *
                star (conj (c_p n₂) * R15Spec.seed N ε F_p n₂ z) := by
        simp only [Complex.ofRealCLM_apply]
        rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        rw [Finset.mul_sum]; rfl
      simp_rw [hpt]
      rw [integral_finsetSum _ fun n₁ hn₁ => integrable_finsetSum _ fun n₂ hn₂ => hpair_int n₁ n₂ hn₁ hn₂]
      refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
      rw [integral_finsetSum _ fun n₂ hn₂ => hpair_int n₁ n₂ hn₁ hn₂]
      refine Finset.sum_congr rfl fun n₂ hn₂ => ?_
      have hfac (z : ℍ) :
          (conj (c_p n₁) * R15Spec.seed N ε F_p n₁ z) * star (conj (c_p n₂) * R15Spec.seed N ε F_p n₂ z) =
            (conj (c_p n₁) * c_p n₂) * (R15Spec.seed N ε F_p n₁ z * star (R15Spec.seed N ε F_p n₂ z)) := by
        simp only [Complex.star_def, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
      simp_rw [hfac]
      exact integral_const_mul _ _
    · have hsum_lp : MemLp (fun z => ∑ n ∈ S, conj (c_p n) * R15Spec.seed N ε F_p n z) 2 (levelMeasure N) := by
        have hgen : ∀ T : Finset ℕ, (∀ n ∈ T, n ∈ S) →
            MemLp (fun z => ∑ n ∈ T, conj (c_p n) * R15Spec.seed N ε F_p n z) 2 (levelMeasure N) := by
          intro T
          refine Finset.induction_on T ?_ ?_
          · intro _; simp
          · intro a s ha ih hsub
            have h1 : MemLp (fun z => conj (c_p a) * R15Spec.seed N ε F_p a z) 2 (levelMeasure N) :=
              (hseed_lp a (hsub a (Finset.mem_insert_self a s))).const_mul _
            have h2 := ih fun n hn => hsub n (Finset.mem_insert_of_mem hn)
            have hsum_eq : (fun z => ∑ n ∈ insert a s, conj (c_p n) * R15Spec.seed N ε F_p n z) =
                fun z => conj (c_p a) * R15Spec.seed N ε F_p a z +
                  ∑ n ∈ s, conj (c_p n) * R15Spec.seed N ε F_p n z :=
              funext fun z => Finset.sum_insert ha
            rw [hsum_eq]; exact h1.add h2
        exact hgen S fun _ h => h
      exact (memLp_two_iff_integrable_sq_norm hsum_lp.aestronglyMeasurable).mp hsum_lp
  -- Step 2: Apply `cuspPoincareSeries_pair_geometric` to every `(n₁, n₂) ∈ S × S`.
  have hpair_geom (n₁ n₂ : ℕ) (hn₁ : n₁ ∈ S) (hn₂ : n₂ ∈ S) :
      (∫ z in gamma0FundamentalDomain N, R15Spec.seed N ε F_p n₁ z * star (R15Spec.seed N ε F_p n₂ z)) =
        (if n₁ = n₂ then
          ((∫ y in Set.Ioi (0 : ℝ), (y ^ 2)⁻¹ * ‖V n₁ y‖ ^ 2 : ℝ) : ℂ)
        else 0) +
        ∑ c ∈ Finset.Icc 1 C₀,
          if hc : c * N ≠ 0 then
            haveI : NeZero (c * N) := ⟨hc⟩
            kloostermanSum (c * N) ((-(ε * (n₁ : ℤ)) : ℤ) : ZMod (c * N))
              ((-(ε * (n₂ : ℤ)) : ℤ) : ZMod (c * N)) *
            ∫ y in Set.Ioi (0 : ℝ),
              ((y ^ 2)⁻¹ : ℂ) * V n₁ y *
                ∫ x : ℝ, V n₂ (y / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
                  cuspPhase (ε * (n₂ : ℤ)) (x / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
                  cuspPhase (ε * (n₁ : ℤ)) x
          else 0 := by
    have hn₁_pos : 0 < n₁ := (Finset.mem_Icc.mp hn₁).1
    have hn₂_pos : 0 < n₂ := (Finset.mem_Icc.mp hn₂).1
    have hM₁ : 0 < 2 * Real.pi * (n₁ : ℝ) := by positivity
    have hM₂ : 0 < 2 * Real.pi * (n₂ : ℝ) := by positivity
    have hV₁_cont : Continuous (V n₁) := scale_continuous _ hF_cont
    have hV₂_cont : Continuous (V n₂) := scale_continuous _ hF_cont
    have hV₁_supp : ∀ t ∉ Set.Icc (d * Real.exp (-8) / (2 * Real.pi * (n₁ : ℝ)))
        (d * Real.exp 8 / (2 * Real.pi * (n₁ : ℝ))), V n₁ t = 0 :=
      scale_support hM₁ hF_supp
    have hV₂_supp : ∀ t ∉ Set.Icc (d * Real.exp (-8) / (2 * Real.pi * (n₂ : ℝ)))
        (d * Real.exp 8 / (2 * Real.pi * (n₂ : ℝ))), V n₂ t = 0 :=
      scale_support hM₂ hF_supp
    set a₁ := d * Real.exp (-8) / (2 * Real.pi * (n₁ : ℝ))
    set b₁ := d * Real.exp 8 / (2 * Real.pi * (n₁ : ℝ))
    set a₂ := d * Real.exp (-8) / (2 * Real.pi * (n₂ : ℝ))
    set b₂ := d * Real.exp 8 / (2 * Real.pi * (n₂ : ℝ))
    have ha₁ : 0 < a₁ := by unfold a₁; positivity
    have ha₂ : 0 < a₂ := by unfold a₂; positivity
    unfold R15Spec.seed
    change (∫ z in R13Mass.gamma0FundamentalDomain N,
        R13Mass.cuspPoincareSeries N (ε * (n₁ : ℤ)) (V n₁) z *
          star (R13Mass.cuspPoincareSeries N (ε * (n₂ : ℤ)) (V n₂) z)) = _
    rw [R13Mass.cuspPoincareSeries_pair_geometric N (ε * (n₁ : ℤ)) (ε * (n₂ : ℤ)) hV₁_cont hV₂_cont ha₁ ha₂ hV₁_supp hV₂_supp]
    -- Show that for any `q : R13Mass.EisensteinDenominator N` with `q.val > C₀ * N`, the `x`-integral vanishes for all `y ∈ [a₁, b₁]`.
    have hq_vanish (q : R13Mass.EisensteinDenominator N) (hq_big : C₀ * N < q.val) (y : ℝ) (hy : y ∈ Set.Icc a₁ b₁) :
        (∫ x : ℝ, R13Mass.cuspPoincareKernel q.val (ε * (n₂ : ℤ)) (V n₂) y x * R13Mass.cuspPhase (-(ε * (n₁ : ℤ))) x) = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      unfold R13Mass.cuspPoincareKernel
      have hy_pos : 0 < y := ha₁.trans_le hy.1
      have hq_pos : (0 : ℝ) < (q.val : ℝ) := by exact_mod_cast q.property.1
      have hD_pos : 0 < (q.val : ℝ) ^ 2 * (x ^ 2 + y ^ 2) := by positivity
      have hq_gt : (C₀ : ℝ) + 1 ≤ (q.val : ℝ) / (N : ℝ) := by
        obtain ⟨k, hk⟩ := q.property.2
        have hk_gt : C₀ < k := by
          by_contra hle; push Not at hle
          have : q.val ≤ C₀ * N := by rw [hk, mul_comm]; exact Nat.mul_le_mul_right N hle
          omega
        have hk_ge : C₀ + 1 ≤ k := hk_gt
        have hcast : (q.val : ℝ) / (N : ℝ) = (k : ℝ) := by
          rw [hk, Nat.cast_mul, mul_div_cancel_left₀ _ (by exact_mod_cast hN_pos.ne')]
        rw [hcast]; exact_mod_cast hk_ge
      have hC0_gt : 16 * Real.pi * Real.exp 8 * ((F * M) / (d * Q')) < (C₀ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hq_lb : 12 * Real.pi * Real.exp 8 * ((d_s : ℝ) * F * M) / d < (q.val : ℝ) := by
        have hN_ge : (d_s : ℝ) * (3 / 4 * Q') ≤ (N : ℝ) := by
          unfold N; push_cast; gcongr
        have h1 : 16 * Real.pi * Real.exp 8 * ((F * M) / (d * Q')) * ((d_s : ℝ) * (3 / 4 * Q')) <
            ((q.val : ℝ) / (N : ℝ)) * (N : ℝ) := by
          have hpos : 0 < (d_s : ℝ) * (3 / 4 * Q') := by positivity
          have hlt := lt_of_lt_of_le hC0_gt hq_gt
          exact (mul_lt_mul_of_pos_right hlt hpos).trans_le
            (mul_le_mul_of_nonneg_left hN_ge (by positivity))
        rw [div_mul_cancel₀ _ (by exact_mod_cast hN_pos.ne')] at h1
        have heq : 16 * Real.pi * Real.exp 8 * ((F * M) / (d * Q')) * ((d_s : ℝ) * (3 / 4 * Q')) =
            12 * Real.pi * Real.exp 8 * ((d_s : ℝ) * F * M) / d := by
          field_simp [hd.ne', hQ'.ne']; ring
        rwa [heq] at h1
      have hn₁_le : (n₁ : ℝ) ≤ 4 * (d_s : ℝ) * F * M :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hn₁).2).trans (Nat.floor_le (by positivity))
      have hn₂_le : (n₂ : ℝ) ≤ 4 * (d_s : ℝ) * F * M :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hn₂).2).trans (Nat.floor_le (by positivity))
      have hy_lo : d * Real.exp (-8) / (8 * Real.pi * ((d_s : ℝ) * F * M)) ≤ y := by
        refine le_trans ?_ hy.1; unfold a₁
        rw [show 8 * Real.pi * ((d_s : ℝ) * F * M) = 2 * Real.pi * (4 * (d_s : ℝ) * F * M) by ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
      have hyD_lt : y / ((q.val : ℝ) ^ 2 * (x ^ 2 + y ^ 2)) < a₂ := by
        have h1 : y / ((q.val : ℝ) ^ 2 * (x ^ 2 + y ^ 2)) ≤ 1 / ((q.val : ℝ) ^ 2 * y) := by
          rw [div_le_div_iff₀ hD_pos (by positivity), one_mul]
          have : y ^ 2 ≤ x ^ 2 + y ^ 2 := le_add_of_nonneg_left (sq_nonneg x)
          nlinarith [sq_nonneg (q.val : ℝ)]
        have h2 : a₂ ≥ d * Real.exp (-8) / (8 * Real.pi * ((d_s : ℝ) * F * M)) := by
          unfold a₂
          rw [show 8 * Real.pi * ((d_s : ℝ) * F * M) = 2 * Real.pi * (4 * (d_s : ℝ) * F * M) by ring]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
        have hprod_gt : 1 < (q.val : ℝ) * (d * Real.exp (-8) / (8 * Real.pi * ((d_s : ℝ) * F * M))) := by
          have h3 : (12 * Real.pi * Real.exp 8 * ((d_s : ℝ) * F * M) / d) *
              (d * Real.exp (-8) / (8 * Real.pi * ((d_s : ℝ) * F * M))) = 3 / 2 := by
            rw [Real.exp_neg]; field_simp [hd.ne', Real.pi_pos.ne', hFM_pos.ne', (Real.exp_pos 8).ne']; ring
          have hlt := mul_lt_mul_of_pos_right hq_lb (by positivity : 0 < d * Real.exp (-8) / (8 * Real.pi * ((d_s : ℝ) * F * M)))
          rw [h3] at hlt; linarith
        have hq2y : 1 / ((q.val : ℝ) ^ 2 * y) < d * Real.exp (-8) / (8 * Real.pi * ((d_s : ℝ) * F * M)) := by
          rw [div_lt_iff₀ (by positivity)]
          set r := d * Real.exp (-8) / (8 * Real.pi * ((d_s : ℝ) * F * M))
          have hr_pos : 0 < r := by unfold r; positivity
          have h1' : 1 < (q.val : ℝ) ^ 2 * r ^ 2 := by
            have := mul_lt_mul'' hprod_gt hprod_gt zero_le_one zero_le_one
            nlinarith
          have h2' : (q.val : ℝ) ^ 2 * r ^ 2 ≤ (q.val : ℝ) ^ 2 * y * r := by
            have : r ≤ y := hy_lo
            nlinarith [sq_nonneg (q.val : ℝ)]
          linarith
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le hq2y h2)
      dsimp only
      rw [hV₂_supp _ (fun hmem => not_le_of_gt hyD_lt hmem.1), zero_mul, zero_mul]
      rfl
    -- Collapse `tsum` over `R13Mass.EisensteinDenominator N` to `Finset.Icc 1 C₀`.
    let qOf (c : ℕ) (hc : 1 ≤ c) : R13Mass.EisensteinDenominator N :=
      ⟨c * N, Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hc) hN_pos, dvd_mul_left N c⟩
    have htsum_eq (y : ℝ) (hy : y ∈ Set.Icc a₁ b₁) :
        (∑' q : R13Mass.EisensteinDenominator N,
          kloostermanSum q.val ((ε * (n₁ : ℤ) : ℤ) : ZMod q.val) ((ε * (n₂ : ℤ) : ℤ) : ZMod q.val) *
            ∫ x : ℝ, R13Mass.cuspPoincareKernel q.val (ε * (n₂ : ℤ)) (V n₂) y x * R13Mass.cuspPhase (-(ε * (n₁ : ℤ))) x) =
        ∑ c ∈ Finset.Icc 1 C₀,
          if hc : c * N ≠ 0 then
            haveI : NeZero (c * N) := ⟨hc⟩
            kloostermanSum (c * N) ((ε * (n₁ : ℤ) : ℤ) : ZMod (c * N)) ((ε * (n₂ : ℤ) : ℤ) : ZMod (c * N)) *
              ∫ x : ℝ, R13Mass.cuspPoincareKernel (c * N) (ε * (n₂ : ℤ)) (V n₂) y x * R13Mass.cuspPhase (-(ε * (n₁ : ℤ))) x
          else 0 := by
      let FinQ : Finset (R13Mass.EisensteinDenominator N) :=
        (Finset.Icc 1 C₀).attach.image fun c => qOf c.1 (Finset.mem_Icc.mp c.2).1
      rw [tsum_eq_sum (s := FinQ)]
      · rw [Finset.sum_image]
        · rw [← Finset.sum_attach (Finset.Icc 1 C₀)]
          refine Finset.sum_congr rfl fun ⟨c, hc⟩ _ => ?_
          have hcn : c * N ≠ 0 := (Nat.mul_pos (Finset.mem_Icc.mp hc).1 hN_pos).ne'
          rw [dite_eq_left hcn]
        · intro a _ b _ hab
          have hval : a.1 * N = b.1 * N := congrArg Subtype.val hab
          exact Subtype.ext (Nat.eq_of_mul_eq_mul_right hN_pos hval)
      · intro q hnot
        have hbig : C₀ * N < q.val := by
          by_contra hle; push Not at hle
          obtain ⟨c, hc⟩ := q.property.2
          have hc_pos : 1 ≤ c := by
            by_contra h0; have hc0 : c = 0 := by omega
            have := q.property.1; rw [hc, hc0, mul_zero] at this; omega
          have hc_le : c ≤ C₀ := by
            have hmul : c * N ≤ C₀ * N := by rw [mul_comm, ← hc]; exact hle
            exact Nat.le_of_mul_le_mul_right hmul hN_pos
          apply hnot
          refine Finset.mem_image.mpr ⟨⟨c, Finset.mem_Icc.mpr ⟨hc_pos, hc_le⟩⟩, Finset.mem_attach _ _, ?_⟩
          apply Subtype.ext; dsimp [qOf]; rw [mul_comm, ← hc]
        rw [hq_vanish q hbig y hy, mul_zero]
    -- Split the `y`-integral over `Ioi 0` into `[a₁, b₁]`, separate diagonal + off-diagonal, and swap `∑ c` outside `∫ y`.
    have hIoi_eq_Icc (f : ℝ → ℂ) (hf0 : ∀ y ∈ Set.Ioi (0 : ℝ), y ∉ Set.Icc a₁ b₁ → f y = 0) :
        (∫ y in Set.Ioi (0 : ℝ), f y) = ∫ y in Set.Icc a₁ b₁, f y := by
      have hsub : Set.Icc a₁ b₁ ⊆ Set.Ioi (0 : ℝ) := fun y hy => ha₁.trans_le hy.1
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy2 : y ∈ Set.Icc a₁ b₁
      · rw [Set.indicator_of_mem (hsub hy2), Set.indicator_of_mem hy2]
      · rw [Set.indicator_of_notMem hy2]
        by_cases hy1 : y ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hy1, hf0 y hy1 hy2]
        · rw [Set.indicator_of_notMem hy1]
    rw [hIoi_eq_Icc _ fun y _ hnot => by rw [hV₁_supp y hnot, zero_mul, smul_zero]]
    have hcongr_y :
        (∫ y in Set.Icc a₁ b₁, (y ^ 2)⁻¹ • (V n₁ y * star ((if ε * (n₂ : ℤ) = ε * (n₁ : ℤ) then V n₂ y else 0) +
          ∑' q : R13Mass.EisensteinDenominator N,
            kloostermanSum q.val ((ε * (n₁ : ℤ) : ℤ) : ZMod q.val) ((ε * (n₂ : ℤ) : ℤ) : ZMod q.val) *
              ∫ x : ℝ, R13Mass.cuspPoincareKernel q.val (ε * (n₂ : ℤ)) (V n₂) y x * R13Mass.cuspPhase (-(ε * (n₁ : ℤ))) x))) =
        ∫ y in Set.Icc a₁ b₁,
          ((if n₁ = n₂ then (((y ^ 2)⁻¹ * ‖V n₁ y‖ ^ 2 : ℝ) : ℂ) else 0) +
          ∑ c ∈ Finset.Icc 1 C₀,
            if hc : c * N ≠ 0 then
              haveI : NeZero (c * N) := ⟨hc⟩
              kloostermanSum (c * N) ((-(ε * (n₁ : ℤ)) : ℤ) : ZMod (c * N))
                ((-(ε * (n₂ : ℤ)) : ℤ) : ZMod (c * N)) *
              (((y ^ 2)⁻¹ : ℂ) * V n₁ y *
                ∫ x : ℝ, V n₂ (y / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
                  cuspPhase (ε * (n₂ : ℤ)) (x / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
                  cuspPhase (ε * (n₁ : ℤ)) x)
            else 0) := by
      refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
      rw [htsum_eq y hy, star_add, mul_add, smul_add]
      congr 1
      · by_cases heq : n₁ = n₂
        · subst heq
          rw [ite_eq_left rfl, ite_eq_left rfl, Complex.real_smul, Complex.star_def,
            Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
        · have hne : ε * (n₂ : ℤ) ≠ ε * (n₁ : ℤ) := fun h => heq (by exact_mod_cast (mul_left_cancel₀ hε0 h).symm)
          rw [ite_eq_right hne, ite_eq_right heq, star_zero, mul_zero, smul_zero]
      · rw [star_sum, Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs with hc
        · have : NeZero (c * N) := ⟨hc⟩
          rw [star_mul, star_kloostermanSum, Complex.real_smul]
          have hconj_int :
              star (∫ x : ℝ, R13Mass.cuspPoincareKernel (c * N) (ε * (n₂ : ℤ)) (V n₂) y x * R13Mass.cuspPhase (-(ε * (n₁ : ℤ))) x) =
              ∫ x : ℝ, V n₂ (y / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
                cuspPhase (ε * (n₂ : ℤ)) (x / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
                cuspPhase (ε * (n₁ : ℤ)) x := by
            rw [Complex.star_def, ← integral_conj]
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            change star (R13Mass.cuspPoincareKernel (c * N) (ε * (n₂ : ℤ)) (V n₂) y x * cuspPhase (-(ε * (n₁ : ℤ))) x) = _
            unfold R13Mass.cuspPoincareKernel
            change star ((V n₂ _ * cuspPhase _ _) * cuspPhase _ _) = _
            rw [star_mul, star_mul, star_cuspPhase, neg_neg]
            have hV2_real : star (V n₂ (y / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2)))) =
                V n₂ (y / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) := by
              unfold V scaledPoincareProfile F_p
              rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_profile_zero, mul_comm]
            have hph2 : star (cuspPhase (ε * (n₂ : ℤ)) (-(x / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))))) =
                cuspPhase (ε * (n₂ : ℤ)) (x / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) := by
              rw [star_cuspPhase]; unfold cuspPhase; congr 1; push_cast; ring
            rw [hV2_real, hph2]; ring
          rw [hconj_int, Complex.ofReal_inv, Complex.ofReal_pow]; ring
        · simp
    rw [hcongr_y]
    -- Integrability of diagonal and each `c`-term on `Set.Icc a₁ b₁`.
    have hdiag_int : IntegrableOn (fun y : ℝ => if n₁ = n₂ then (((y ^ 2)⁻¹ * ‖V n₁ y‖ ^ 2 : ℝ) : ℂ) else 0)
        (Set.Icc a₁ b₁) := by
      split_ifs
      · exact (Complex.continuous_ofReal.continuousOn.comp
          ((show ContinuousOn (fun y : ℝ => (y ^ 2)⁻¹) (Set.Icc a₁ b₁) from
            (continuousOn_id.pow 2).inv₀ fun y hy => pow_ne_zero 2 (ha₁.trans_le hy.1).ne').mul
            (hV₁_cont.continuousOn.norm.pow 2)) (Set.mapsTo_univ _ _)).integrableOn_Icc
      · exact integrableOn_zero
    have hoff_int (c : ℕ) :
        IntegrableOn (fun y : ℝ =>
          if hc : c * N ≠ 0 then
            haveI : NeZero (c * N) := ⟨hc⟩
            kloostermanSum (c * N) ((-(ε * (n₁ : ℤ)) : ℤ) : ZMod (c * N))
              ((-(ε * (n₂ : ℤ)) : ℤ) : ZMod (c * N)) *
            (((y ^ 2)⁻¹ : ℂ) * V n₁ y *
              ∫ x : ℝ, V n₂ (y / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
                cuspPhase (ε * (n₂ : ℤ)) (x / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
                cuspPhase (ε * (n₁ : ℤ)) x)
          else 0) (Set.Icc a₁ b₁) := by
      split_ifs with hc
      · have : NeZero (c * N) := ⟨hc⟩
        -- The `x`-integrand is continuous in `(y, x)` and supported on `|x| ≤ √(b₁ / a₂) + 1`.
        set B_x : ℝ := Real.sqrt (b₁ / a₂) + 1
        have hBx_pos : 0 < B_x := by unfold B_x; positivity
        let K (y x : ℝ) : ℂ :=
          V n₂ (y / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
            cuspPhase (ε * (n₂ : ℤ)) (x / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
            cuspPhase (ε * (n₁ : ℤ)) x
        have hsupp_x (y : ℝ) (hy : y ∈ Set.Icc a₁ b₁) (x : ℝ) (hx : x ∉ Set.Icc (-B_x) B_x) :
            K y x = 0 := by
          have hypos : 0 < y := ha₁.trans_le hy.1
          have hq1 : (1 : ℝ) ≤ ((c * N : ℕ) : ℝ) := by exact_mod_cast NeZero.pos (c * N)
          have hx_gt : Real.sqrt (b₁ / a₂) < |x| := by
            by_contra hle; push Not at hle; apply hx
            exact abs_le.mp (hle.trans (by unfold B_x; linarith))
          have hx2_gt : b₁ / a₂ < x ^ 2 := by
            have hsq := pow_lt_pow_left₀ hx_gt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
            rw [Real.sq_sqrt (by positivity), sq_abs] at hsq
            exact hsq
          have hD_gt : y / a₂ < ((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2) := by
            have h1 : y / a₂ ≤ b₁ / a₂ := div_le_div_of_nonneg_right hy.2 ha₂.le
            have h2 : x ^ 2 ≤ ((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2) := by
              have hq2 : (1 : ℝ) ≤ ((c * N : ℕ) : ℝ) ^ 2 := one_le_pow₀ hq1
              nlinarith [sq_nonneg x, sq_nonneg y]
            linarith
          have hlt : y / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2)) < a₂ :=
            (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ ha₂).mp hD_gt])
          unfold K
          rw [hV₂_supp _ (fun hm => not_le_of_gt hlt hm.1), zero_mul, zero_mul]
        have hK_eq (y : ℝ) (hy : y ∈ Set.Icc a₁ b₁) :
            (∫ x : ℝ, K y x) = ∫ x in Set.Icc (-B_x) B_x, K y x := by
          rw [← integral_indicator measurableSet_Icc]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          by_cases hx : x ∈ Set.Icc (-B_x) B_x
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx, hsupp_x y hy x hx]
        have hK_cont : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2)
            (Set.Icc a₁ b₁ ×ˢ Set.Icc (-B_x) B_x) := by
          have hD_ne : ∀ p ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc (-B_x) B_x,
              ((c * N : ℕ) : ℝ) ^ 2 * (p.2 ^ 2 + p.1 ^ 2) ≠ 0 := fun p hp => by
            have h1 : 0 < p.1 := ha₁.trans_le hp.1.1
            have hq : (0 : ℝ) < ((c * N : ℕ) : ℝ) := by exact_mod_cast NeZero.pos (c * N)
            positivity
          have hD_cont : ContinuousOn (fun p : ℝ × ℝ => ((c * N : ℕ) : ℝ) ^ 2 * (p.2 ^ 2 + p.1 ^ 2))
              (Set.Icc a₁ b₁ ×ˢ Set.Icc (-B_x) B_x) :=
            continuousOn_const.mul ((continuousOn_snd.pow 2).add (continuousOn_fst.pow 2))
          have h1 : ContinuousOn (fun p : ℝ × ℝ => V n₂ (p.1 / (((c * N : ℕ) : ℝ) ^ 2 * (p.2 ^ 2 + p.1 ^ 2))))
              (Set.Icc a₁ b₁ ×ˢ Set.Icc (-B_x) B_x) :=
            hV₂_cont.comp_continuousOn (continuousOn_fst.div hD_cont hD_ne)
          have hph_cont (m : ℤ) : Continuous (cuspPhase m) := by unfold cuspPhase; fun_prop
          have h2 : ContinuousOn (fun p : ℝ × ℝ => cuspPhase (ε * (n₂ : ℤ))
                (p.2 / (((c * N : ℕ) : ℝ) ^ 2 * (p.2 ^ 2 + p.1 ^ 2))))
              (Set.Icc a₁ b₁ ×ˢ Set.Icc (-B_x) B_x) :=
            (hph_cont _).comp_continuousOn (continuousOn_snd.div hD_cont hD_ne)
          have h3 : ContinuousOn (fun p : ℝ × ℝ => cuspPhase (ε * (n₁ : ℤ)) p.2)
              (Set.Icc a₁ b₁ ×ˢ Set.Icc (-B_x) B_x) :=
            (hph_cont _).comp_continuousOn continuousOn_snd
          exact (h1.mul h2).mul h3
        have hK_int_prod : Integrable (fun p : ℝ × ℝ => K p.1 p.2)
            ((volume.restrict (Set.Icc a₁ b₁)).prod (volume.restrict (Set.Icc (-B_x) B_x))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          exact hK_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        have hK_int_y : IntegrableOn (fun y : ℝ => ∫ x in Set.Icc (-B_x) B_x, K y x) (Set.Icc a₁ b₁) :=
          hK_int_prod.integral_prod_left
        have hK_int_y' : IntegrableOn (fun y : ℝ => ∫ x : ℝ, K y x) (Set.Icc a₁ b₁) :=
          hK_int_y.congr_fun (fun y hy => (hK_eq y hy).symm) measurableSet_Icc
        have hpref_cont : ContinuousOn (fun y : ℝ =>
            kloostermanSum (c * N) ((-(ε * (n₁ : ℤ)) : ℤ) : ZMod (c * N))
              ((-(ε * (n₂ : ℤ)) : ℤ) : ZMod (c * N)) * (((y ^ 2)⁻¹ : ℂ) * V n₁ y)) (Set.Icc a₁ b₁) := by
          have hy2R : ContinuousOn (fun y : ℝ => (y ^ 2)⁻¹) (Set.Icc a₁ b₁) :=
            (continuousOn_id.pow 2).inv₀ fun y hy => pow_ne_zero 2 (ha₁.trans_le hy.1).ne'
          have hy2 : ContinuousOn (fun y : ℝ => ((y ^ 2)⁻¹ : ℂ)) (Set.Icc a₁ b₁) :=
            (Complex.continuous_ofReal.comp_continuousOn hy2R).congr fun y _ => by simp
          exact continuousOn_const.mul (hy2.mul hV₁_cont.continuousOn)
        obtain ⟨M_p, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn hpref_cont
        have hmul_int : IntegrableOn (fun y : ℝ =>
            (kloostermanSum (c * N) ((-(ε * (n₁ : ℤ)) : ℤ) : ZMod (c * N))
              ((-(ε * (n₂ : ℤ)) : ℤ) : ZMod (c * N)) * (((y ^ 2)⁻¹ : ℂ) * V n₁ y)) * ∫ x : ℝ, K y x)
            (Set.Icc a₁ b₁) :=
          hK_int_y'.bdd_mul (hpref_cont.aestronglyMeasurable measurableSet_Icc)
            (ae_restrict_of_forall_mem measurableSet_Icc hMp)
        exact hmul_int.congr_fun (fun y _ => by dsimp only [K]; ring) measurableSet_Icc
      · exact integrableOn_zero
    rw [integral_add hdiag_int (integrable_finsetSum _ fun c _ => hoff_int c),
      integral_finsetSum _ fun c _ => hoff_int c]
    congr 1
    · by_cases heq : n₁ = n₂
      · simp only [heq, ↓reduceIte]
        have hIoi :
            (∫ y in Set.Ioi (0 : ℝ), (y ^ 2)⁻¹ * ‖V n₂ y‖ ^ 2) =
              ∫ y in Set.Icc a₁ b₁, (y ^ 2)⁻¹ * ‖V n₂ y‖ ^ 2 := by
          have hsub : Set.Icc a₁ b₁ ⊆ Set.Ioi (0 : ℝ) := fun y hy => ha₁.trans_le hy.1
          rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          by_cases hy2 : y ∈ Set.Icc a₁ b₁
          · rw [Set.indicator_of_mem (hsub hy2), Set.indicator_of_mem hy2]
          · rw [Set.indicator_of_notMem hy2]
            by_cases hy1 : y ∈ Set.Ioi (0 : ℝ)
            · rw [Set.indicator_of_mem hy1, ← heq, hV₁_supp y hy2, norm_zero, zero_pow two_ne_zero, mul_zero]
            · rw [Set.indicator_of_notMem hy1]
        rw [hIoi, ← Complex.ofRealCLM_apply, ← ContinuousLinearMap.integral_comp_comm _]
        · rfl
        · rw [← heq]
          exact ((show ContinuousOn (fun y : ℝ => (y ^ 2)⁻¹) (Set.Icc a₁ b₁) from
              (continuousOn_id.pow 2).inv₀ fun y hy => pow_ne_zero 2 (ha₁.trans_le hy.1).ne').mul
            (hV₁_cont.continuousOn.norm.pow 2)).integrableOn_Icc
      · simp only [heq, ↓reduceIte, integral_zero]
    · refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs with hc
      · have : NeZero (c * N) := ⟨hc⟩
        rw [integral_const_mul]
        congr 1
        symm
        exact hIoi_eq_Icc _ fun y _ hnot => by rw [hV₁_supp y hnot, mul_zero, zero_mul]
      · simp
  -- Step 3: Assemble `diagTerm` and transform the off-diagonal sum into `(u, ξ)` coordinates.
  let diagTerm : ℝ := ∑ n ∈ S, ‖c_p n‖ ^ 2 * ∫ y in Set.Ioi (0 : ℝ), (y ^ 2)⁻¹ * ‖V n y‖ ^ 2
  have hdiag_le : diagTerm ≤ 16 * coeffSq S c_p := by
    unfold diagTerm coeffSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have := diag_profile_integral_le hd (Finset.mem_Icc.mp hn).1
    calc ‖c_p n‖ ^ 2 * ∫ y in Set.Ioi (0 : ℝ), (y ^ 2)⁻¹ * ‖V n y‖ ^ 2
        ≤ ‖c_p n‖ ^ 2 * 16 := mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = 16 * ‖c_p n‖ ^ 2 := by ring
  refine ⟨diagTerm, hdiag_le, ?_⟩
  rw [hcost_expand]
  have hsplit :
      (∑ n₁ ∈ S, ∑ n₂ ∈ S, conj (c_p n₁) * c_p n₂ *
        ∫ z in gamma0FundamentalDomain N, R15Spec.seed N ε F_p n₁ z * star (R15Spec.seed N ε F_p n₂ z)) =
      (diagTerm : ℂ) +
        ∑ c ∈ Finset.Icc 1 C₀,
          if hc : c * N ≠ 0 then
            haveI : NeZero (c * N) := ⟨hc⟩
            ∑ n₁ ∈ S, ∑ n₂ ∈ S, conj (c_p n₁) * c_p n₂ *
              (kloostermanSum (c * N) ((-(ε * (n₁ : ℤ)) : ℤ) : ZMod (c * N))
                ((-(ε * (n₂ : ℤ)) : ℤ) : ZMod (c * N)) *
              ∫ y in Set.Ioi (0 : ℝ),
                ((y ^ 2)⁻¹ : ℂ) * V n₁ y *
                  ∫ x : ℝ, V n₂ (y / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
                    cuspPhase (ε * (n₂ : ℤ)) (x / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
                    cuspPhase (ε * (n₁ : ℤ)) x)
          else 0 := by
    have h1 :
        (∑ n₁ ∈ S, ∑ n₂ ∈ S, conj (c_p n₁) * c_p n₂ *
          ∫ z in gamma0FundamentalDomain N, R15Spec.seed N ε F_p n₁ z * star (R15Spec.seed N ε F_p n₂ z)) =
        (∑ n₁ ∈ S, ∑ n₂ ∈ S, conj (c_p n₁) * c_p n₂ *
          if n₁ = n₂ then ((∫ y in Set.Ioi (0 : ℝ), (y ^ 2)⁻¹ * ‖V n₁ y‖ ^ 2 : ℝ) : ℂ) else 0) +
        ∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ c ∈ Finset.Icc 1 C₀,
          if hc : c * N ≠ 0 then
            haveI : NeZero (c * N) := ⟨hc⟩
            conj (c_p n₁) * c_p n₂ *
              (kloostermanSum (c * N) ((-(ε * (n₁ : ℤ)) : ℤ) : ZMod (c * N))
                ((-(ε * (n₂ : ℤ)) : ℤ) : ZMod (c * N)) *
              ∫ y in Set.Ioi (0 : ℝ),
                ((y ^ 2)⁻¹ : ℂ) * V n₁ y *
                  ∫ x : ℝ, V n₂ (y / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
                    cuspPhase (ε * (n₂ : ℤ)) (x / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
                    cuspPhase (ε * (n₁ : ℤ)) x)
          else 0 := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n₁ hn₁ => Finset.sum_congr rfl fun n₂ hn₂ => ?_
      rw [hpair_geom n₁ n₂ hn₁ hn₂, mul_add, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
    rw [h1]; congr 1
    · unfold diagTerm; push_cast
      refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
      rw [Finset.sum_eq_single n₁]
      · rw [ite_eq_left rfl, mul_comm (conj (c_p n₁)), Complex.mul_conj']
      · intro n₂ _ hne; rw [ite_eq_right hne.symm, mul_zero]
      · intro hnot; exact absurd hn₁ hnot
    · trans (∑ c ∈ Finset.Icc 1 C₀, ∑ n₁ ∈ S, ∑ n₂ ∈ S,
        if hc : c * N ≠ 0 then
          haveI : NeZero (c * N) := ⟨hc⟩
          conj (c_p n₁) * c_p n₂ *
            (kloostermanSum (c * N) ((-(ε * (n₁ : ℤ)) : ℤ) : ZMod (c * N))
              ((-(ε * (n₂ : ℤ)) : ℤ) : ZMod (c * N)) *
            ∫ y in Set.Ioi (0 : ℝ),
              ((y ^ 2)⁻¹ : ℂ) * V n₁ y *
                ∫ x : ℝ, V n₂ (y / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
                  cuspPhase (ε * (n₂ : ℤ)) (x / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
                  cuspPhase (ε * (n₁ : ℤ)) x)
        else 0)
      · calc
          _ = ∑ n₁ ∈ S, ∑ c ∈ Finset.Icc 1 C₀, ∑ n₂ ∈ S,
                if hc : c * N ≠ 0 then
                  haveI : NeZero (c * N) := ⟨hc⟩
                  conj (c_p n₁) * c_p n₂ *
                    (kloostermanSum (c * N) ((-(ε * (n₁ : ℤ)) : ℤ) : ZMod (c * N))
                      ((-(ε * (n₂ : ℤ)) : ℤ) : ZMod (c * N)) *
                    ∫ y in Set.Ioi (0 : ℝ),
                      ((y ^ 2)⁻¹ : ℂ) * V n₁ y *
                        ∫ x : ℝ, V n₂ (y / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
                          cuspPhase (ε * (n₂ : ℤ)) (x / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
                          cuspPhase (ε * (n₁ : ℤ)) x)
                else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      · refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs with hc
        · rfl
        · simp
  rw [hsplit]; congr 1
  refine Finset.sum_congr rfl fun c hc_mem => ?_
  have hc_pos : 0 < c := (Finset.mem_Icc.mp hc_mem).1
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have hcn_eq : c * N = c * d_s * q' := by unfold N; ring
  have hcn_ne : c * N ≠ 0 := (Nat.mul_pos hc_pos hN_pos).ne'
  have hcdq_ne : c * d_s * q' ≠ 0 := by rw [← hcn_eq]; exact hcn_ne
  rw [dite_eq_left hcn_ne, dite_eq_left hcdq_ne]
  have : NeZero (c * N) := ⟨hcn_ne⟩
  have : NeZero (c * d_s * q') := ⟨hcdq_ne⟩
  -- Collapse `conj (c_p n₁)` and `c_p n₂` into `(f₁, m₁, f₂, m₂)` sums.
  have hconj_cp (n : ℕ) : conj (c_p n) = prodCoeff d_s (fun x => conj (Φ x)) (fun x => conj (W x)) F M n := by
    unfold c_p prodCoeff; rw [map_sum]
    refine Finset.sum_congr rfl fun f _ => by split_ifs <;> simp
  have hΦc_supp : ∀ x ∉ Set.Icc (F / 2) (2 * F), conj (Φ x) = 0 := fun x hx => by simp [hΦ_supp x hx]
  have hWc_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), conj (W x) = 0 := fun x hx => by simp [hW_supp x hx]
  have hcollapse :
      (∑ n₁ ∈ S, ∑ n₂ ∈ S, conj (c_p n₁) * c_p n₂ *
        (kloostermanSum (c * N) ((-(ε * (n₁ : ℤ)) : ℤ) : ZMod (c * N))
          ((-(ε * (n₂ : ℤ)) : ℤ) : ZMod (c * N)) *
        ∫ y in Set.Ioi (0 : ℝ),
          ((y ^ 2)⁻¹ : ℂ) * V n₁ y *
            ∫ x : ℝ, V n₂ (y / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
              cuspPhase (ε * (n₂ : ℤ)) (x / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
              cuspPhase (ε * (n₁ : ℤ)) x)) =
      ∑ f₁ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          conj (Φ (f₁ : ℝ)) * conj (W (m₁ : ℝ)) * Φ (f₂ : ℝ) * W (m₂ : ℝ) *
          (kloostermanSum (c * d_s * q')
            ((-(ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
            ((-(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q')) *
          ∫ y in Set.Ioi (0 : ℝ),
            ((y ^ 2)⁻¹ : ℂ) * V (d_s * f₁ * m₁) y *
              ∫ x : ℝ, V (d_s * f₂ * m₂) (y / (((c * d_s * q' : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
                cuspPhase (ε * ((d_s * f₂ * m₂ : ℕ) : ℤ))
                  (x / (((c * d_s * q' : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
                cuspPhase (ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) x) := by
    have hk_congr (a b : ℤ) :
        kloostermanSum (c * N) (a : ZMod (c * N)) (b : ZMod (c * N)) =
        kloostermanSum (c * d_s * q') (a : ZMod (c * d_s * q')) (b : ZMod (c * d_s * q')) :=
      kloostermanSum_eq_of_eq hcn_eq a b
    have hinner (n₁ : ℕ) :
        (∑ n₂ ∈ S, conj (c_p n₁) * c_p n₂ *
          (kloostermanSum (c * N) ((-(ε * (n₁ : ℤ)) : ℤ) : ZMod (c * N))
            ((-(ε * (n₂ : ℤ)) : ℤ) : ZMod (c * N)) *
          ∫ y in Set.Ioi (0 : ℝ), ((y ^ 2)⁻¹ : ℂ) * V n₁ y *
            ∫ x : ℝ, V n₂ (y / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
              cuspPhase (ε * (n₂ : ℤ)) (x / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
              cuspPhase (ε * (n₁ : ℤ)) x)) =
        conj (c_p n₁) * ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          Φ (f₂ : ℝ) * W (m₂ : ℝ) *
          (kloostermanSum (c * d_s * q') ((-(ε * (n₁ : ℤ)) : ℤ) : ZMod (c * d_s * q'))
            ((-(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q')) *
          ∫ y in Set.Ioi (0 : ℝ), ((y ^ 2)⁻¹ : ℂ) * V n₁ y *
            ∫ x : ℝ, V (d_s * f₂ * m₂) (y / (((c * d_s * q' : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
              cuspPhase (ε * ((d_s * f₂ * m₂ : ℕ) : ℤ))
                (x / (((c * d_s * q' : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
              cuspPhase (ε * (n₁ : ℤ)) x) := by
      have hrew :
          (∑ n₂ ∈ S, conj (c_p n₁) * c_p n₂ *
            (kloostermanSum (c * N) ((-(ε * (n₁ : ℤ)) : ℤ) : ZMod (c * N))
              ((-(ε * (n₂ : ℤ)) : ℤ) : ZMod (c * N)) *
            ∫ y in Set.Ioi (0 : ℝ), ((y ^ 2)⁻¹ : ℂ) * V n₁ y *
              ∫ x : ℝ, V n₂ (y / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
                cuspPhase (ε * (n₂ : ℤ)) (x / (((c * N : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
                cuspPhase (ε * (n₁ : ℤ)) x)) =
          conj (c_p n₁) * ∑ n₂ ∈ S, c_p n₂ *
            (kloostermanSum (c * d_s * q') ((-(ε * (n₁ : ℤ)) : ℤ) : ZMod (c * d_s * q'))
              ((-(ε * (n₂ : ℤ)) : ℤ) : ZMod (c * d_s * q')) *
            ∫ y in Set.Ioi (0 : ℝ), ((y ^ 2)⁻¹ : ℂ) * V n₁ y *
              ∫ x : ℝ, V n₂ (y / (((c * d_s * q' : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
                cuspPhase (ε * (n₂ : ℤ)) (x / (((c * d_s * q' : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
                cuspPhase (ε * (n₁ : ℤ)) x) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n₂ _ => ?_
        rw [hk_congr, hcn_eq]; ring
      rw [hrew, sum_prodCoeff_eq hd_s hF hM hΦ_supp hW_supp]
    simp_rw [hinner, hconj_cp]
    rw [sum_prodCoeff_eq hd_s hF hM hΦc_supp hWc_supp]
    refine Finset.sum_congr rfl fun f₁ _ => Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f₂ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m₂ _ => by ring
  rw [hcollapse]
  -- Change `(y, x) ↦ (u, ξ)` for each `(f₁, m₁, f₂, m₂)` term, then pull `∑ f₁, ∑ m₁, ∑ f₂, ∑ m₂` inside `∫ u ∫ ξ`.
  set α : ℝ := (c : ℝ) * Q' / (2 * Real.pi * F * M)
  set τ : ℝ := (q' : ℝ) / Q'
  have hα_pos : 0 < α := by unfold α; positivity
  have hτ_lo : 3 / 4 ≤ τ := (le_div_iff₀ hQ').mpr (by linarith)
  have hτ_hi : τ ≤ 5 := (div_le_iff₀ hQ').mpr (by linarith)
  have hτ_pos : 0 < τ := by linarith
  have hu_lo_pos : 0 < u_lo := by unfold u_lo; positivity
  let term (f₁ m₁ f₂ m₂ : ℕ) (u ξ : ℝ) : ℂ :=
    let Rsq := ξ ^ 2 + (α * u) ^ 2
    if prodRsqMin ≤ Rsq then
      ((((c : ℝ) * (d_s : ℝ) * Q')⁻¹ * u⁻¹ * (τ * Real.sqrt Rsq)⁻¹ : ℝ) : ℂ) *
        (conj (Φ (f₁ : ℝ)) * conj (W (m₁ : ℝ)) * Φ (f₂ : ℝ) * W (m₂ : ℝ) *
        F_p (u * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M)) *
        F_p (u * (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / τ ^ 2) / Rsq) *
        Complex.exp (2 * ↑Real.pi * Complex.I *
          (((ε : ℝ) * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) * ξ : ℝ) : ℂ)) *
        Complex.exp (2 * ↑Real.pi * Complex.I *
          (((ε : ℝ) * ((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) * (ξ / (τ ^ 2 * Rsq)) : ℝ) : ℂ)) *
        kloostermanSum (c * d_s * q')
          ((-(ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
          ((-(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q')))
    else 0
  have hterm_eq (f₁ m₁ f₂ m₂ : ℕ) :
      conj (Φ (f₁ : ℝ)) * conj (W (m₁ : ℝ)) * Φ (f₂ : ℝ) * W (m₂ : ℝ) *
        (kloostermanSum (c * d_s * q')
          ((-(ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
          ((-(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q')) *
        ∫ y in Set.Ioi (0 : ℝ),
          ((y ^ 2)⁻¹ : ℂ) * V (d_s * f₁ * m₁) y *
            ∫ x : ℝ, V (d_s * f₂ * m₂) (y / (((c * d_s * q' : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
              cuspPhase (ε * ((d_s * f₂ * m₂ : ℕ) : ℤ))
                (x / (((c * d_s * q' : ℕ) : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) *
              cuspPhase (ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) x) =
      ∫ u in Set.Icc u_lo u_hi, ∫ ξ in Set.Icc (-prodXiMax) prodXiMax, term f₁ m₁ f₂ m₂ u ξ := by
    by_cases hact : (f₁ : ℝ) ∈ Set.Icc (F / 2) (2 * F) ∧ (m₁ : ℝ) ∈ Set.Icc (M / 2) (2 * M) ∧
        (f₂ : ℝ) ∈ Set.Icc (F / 2) (2 * F) ∧ (m₂ : ℝ) ∈ Set.Icc (M / 2) (2 * M)
    · obtain ⟨hf₁, hm₁, hf₂, hm₂⟩ := hact
      set Cy : ℝ := 2 * Real.pi * ((d_s : ℝ) * F * M)
      set Cx : ℝ := (c : ℝ) * (d_s : ℝ) * Q'
      have hCy_pos : 0 < Cy := by unfold Cy; positivity
      have hCx_pos : 0 < Cx := by unfold Cx; positivity
      -- Change `y = Cy⁻¹ * u` on `Ioi 0`.
      have hy_chg (g : ℝ → ℂ) :
          (∫ y in Set.Ioi (0 : ℝ), g y) = ((Cy⁻¹ : ℝ) : ℂ) * ∫ u in Set.Ioi (0 : ℝ), g (Cy⁻¹ * u) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
        have h1 := Measure.integral_comp_mul_left (Set.indicator (Set.Ioi (0 : ℝ)) g) Cy⁻¹
        rw [inv_inv, abs_of_pos hCy_pos, Complex.real_smul] at h1
        have h2 := congrArg (fun z : ℂ => ((Cy⁻¹ : ℝ) : ℂ) * z) h1
        rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hCy_pos.ne', Complex.ofReal_one, one_mul] at h2
        rw [← h2]; congr 1
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        by_cases hu : 0 < u
        · have hcu : 0 < Cy⁻¹ * u := mul_pos (inv_pos.mpr hCy_pos) hu
          dsimp only
          rw [Set.indicator_of_mem hcu, Set.indicator_of_mem hu]
        · have hcu : ¬ (0 < Cy⁻¹ * u) := fun h => hu (pos_of_mul_pos_right h (inv_pos.mpr hCy_pos).le)
          dsimp only
          rw [Set.indicator_of_notMem hcu, Set.indicator_of_notMem hu]
      -- Change `x = Cx⁻¹ * ξ` on `ℝ`.
      have hx_chg (g : ℝ → ℂ) :
          (∫ x : ℝ, g x) = ((Cx⁻¹ : ℝ) : ℂ) * ∫ ξ : ℝ, g (Cx⁻¹ * ξ) := by
        have h1 := Measure.integral_comp_mul_left g Cx⁻¹
        rw [inv_inv, abs_of_pos hCx_pos, Complex.real_smul] at h1
        have h2 := congrArg (fun z : ℂ => ((Cx⁻¹ : ℝ) : ℂ) * z) h1
        rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hCx_pos.ne', Complex.ofReal_one, one_mul] at h2
        exact h2.symm
      rw [hy_chg]
      -- Pull outer constants inside `∫ u` and `∫ ξ`, simplify pointwise, and restrict `u` to `[u_lo, u_hi]` and `ξ` to `[-prodXiMax, prodXiMax]`.
      have hinner_u (u : ℝ) (hu : 0 < u) :
          conj (Φ (f₁ : ℝ)) * conj (W (m₁ : ℝ)) * Φ (f₂ : ℝ) * W (m₂ : ℝ) *
            (kloostermanSum (c * d_s * q')
              ((-(ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
              ((-(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q')) *
            (((Cy⁻¹ : ℝ) : ℂ) * (((((Cy⁻¹ * u : ℝ) : ℂ) ^ 2)⁻¹) * V (d_s * f₁ * m₁) (Cy⁻¹ * u) *
              ∫ x : ℝ, V (d_s * f₂ * m₂) ((Cy⁻¹ * u) / (((c * d_s * q' : ℕ) : ℝ) ^ 2 * (x ^ 2 + (Cy⁻¹ * u) ^ 2))) *
                cuspPhase (ε * ((d_s * f₂ * m₂ : ℕ) : ℤ))
                  (x / (((c * d_s * q' : ℕ) : ℝ) ^ 2 * (x ^ 2 + (Cy⁻¹ * u) ^ 2))) *
                cuspPhase (ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) x))) =
          if u ∈ Set.Icc u_lo u_hi then
            ∫ ξ in Set.Icc (-prodXiMax) prodXiMax, term f₁ m₁ f₂ m₂ u ξ
          else 0 := by
        have harg1 : 2 * Real.pi * ((d_s * f₁ * m₁ : ℕ) : ℝ) * (Cy⁻¹ * u) =
            u * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M) := by
          unfold Cy; push_cast; field_simp [Real.pi_pos.ne', hd_sR.ne', hF_pos.ne', hM_pos.ne']
        by_cases hu_mem : u ∈ Set.Icc u_lo u_hi
        · rw [ite_eq_left hu_mem, hx_chg]
          have hpull :
              conj (Φ (f₁ : ℝ)) * conj (W (m₁ : ℝ)) * Φ (f₂ : ℝ) * W (m₂ : ℝ) *
                (kloostermanSum (c * d_s * q')
                  ((-(ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
                  ((-(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q')) *
                (((Cy⁻¹ : ℝ) : ℂ) * (((((Cy⁻¹ * u : ℝ) : ℂ) ^ 2)⁻¹) * V (d_s * f₁ * m₁) (Cy⁻¹ * u) *
                  (((Cx⁻¹ : ℝ) : ℂ) * ∫ ξ : ℝ,
                    V (d_s * f₂ * m₂) ((Cy⁻¹ * u) / (((c * d_s * q' : ℕ) : ℝ) ^ 2 * ((Cx⁻¹ * ξ) ^ 2 + (Cy⁻¹ * u) ^ 2))) *
                      cuspPhase (ε * ((d_s * f₂ * m₂ : ℕ) : ℤ))
                        ((Cx⁻¹ * ξ) / (((c * d_s * q' : ℕ) : ℝ) ^ 2 * ((Cx⁻¹ * ξ) ^ 2 + (Cy⁻¹ * u) ^ 2))) *
                      cuspPhase (ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) (Cx⁻¹ * ξ))))) =
              ∫ ξ : ℝ,
                conj (Φ (f₁ : ℝ)) * conj (W (m₁ : ℝ)) * Φ (f₂ : ℝ) * W (m₂ : ℝ) *
                  kloostermanSum (c * d_s * q')
                    ((-(ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
                    ((-(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q')) *
                  (((Cy⁻¹ : ℝ) : ℂ) * ((((Cy⁻¹ * u : ℝ) : ℂ) ^ 2)⁻¹) * V (d_s * f₁ * m₁) (Cy⁻¹ * u) * ((Cx⁻¹ : ℝ) : ℂ)) *
                  (V (d_s * f₂ * m₂) ((Cy⁻¹ * u) / (((c * d_s * q' : ℕ) : ℝ) ^ 2 * ((Cx⁻¹ * ξ) ^ 2 + (Cy⁻¹ * u) ^ 2))) *
                    cuspPhase (ε * ((d_s * f₂ * m₂ : ℕ) : ℤ))
                      ((Cx⁻¹ * ξ) / (((c * d_s * q' : ℕ) : ℝ) ^ 2 * ((Cx⁻¹ * ξ) ^ 2 + (Cy⁻¹ * u) ^ 2))) *
                    cuspPhase (ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) (Cx⁻¹ * ξ)) := by
            rw [integral_const_mul]; ring
          rw [hpull, ← integral_indicator measurableSet_Icc]
          refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          set Rsq : ℝ := ξ ^ 2 + (α * u) ^ 2
          have hRsq_pos : 0 < Rsq := by unfold Rsq; positivity
          have hD_eq : ((c * d_s * q' : ℕ) : ℝ) ^ 2 * ((Cx⁻¹ * ξ) ^ 2 + (Cy⁻¹ * u) ^ 2) = τ ^ 2 * Rsq := by
            unfold Rsq τ α Cx Cy; push_cast
            field_simp [hcR.ne', hd_sR.ne', hQ'.ne', Real.pi_pos.ne', hF_pos.ne', hM_pos.ne']
          have harg2 : 2 * Real.pi * ((d_s * f₂ * m₂ : ℕ) : ℝ) * ((Cy⁻¹ * u) / (τ ^ 2 * Rsq)) =
              u * (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / τ ^ 2) / Rsq := by
            unfold Cy; push_cast
            field_simp [Real.pi_pos.ne', hd_sR.ne', hF_pos.ne', hM_pos.ne', hτ_pos.ne', hRsq_pos.ne']
          have hx2_lo : (1 / 2 : ℝ) ≤ (f₂ : ℝ) / F := (le_div_iff₀ hF_pos).mpr (by linarith [hf₂.1])
          have hx2_hi : (f₂ : ℝ) / F ≤ 2 := (div_le_iff₀ hF_pos).mpr (by linarith [hf₂.2])
          have hy2_lo : (1 / 2 : ℝ) ≤ (m₂ : ℝ) / M := (le_div_iff₀ hM_pos).mpr (by linarith [hm₂.1])
          have hy2_hi : (m₂ : ℝ) / M ≤ 2 := (div_le_iff₀ hM_pos).mpr (by linarith [hm₂.2])
          by_cases hmem2 : u * (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / τ ^ 2) / Rsq ∈
              Set.Icc (d * Real.exp (-8)) (d * Real.exp 8)
          · have hRsq_lo : prodRsqMin ≤ Rsq := by
              have h1 := (div_le_iff₀ hRsq_pos).mp hmem2.2
              have hnum_lo : u_lo * ((1 / 2) * (1 / 2) / 5 ^ 2) ≤ u * (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / τ ^ 2) := by
                have hτ2 : τ ^ 2 ≤ 5 ^ 2 := pow_le_pow_left₀ hτ_pos.le hτ_hi 2
                have hprod : (1 / 2 : ℝ) * (1 / 2) ≤ ((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) := by gcongr
                have hdiv : (1 / 2 : ℝ) * (1 / 2) / 5 ^ 2 ≤ ((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / τ ^ 2 :=
                  div_le_div₀ (by positivity) hprod (by positivity) hτ2
                exact mul_le_mul hu_mem.1 hdiv (by positivity) hu.le
              have heq : u_lo * ((1 / 2) * (1 / 2) / 5 ^ 2) / (d * Real.exp 8) = prodRsqMin := by
                unfold u_lo prodRsqMin
                rw [show (-16 : ℝ) = -8 - 8 by norm_num, Real.exp_sub]
                field_simp [hd.ne', (Real.exp_pos 8).ne']; ring
              rw [← heq, div_le_iff₀ (by positivity)]; linarith
            have hRsq_hi : Rsq ≤ prodXiMax ^ 2 := by
              have h1 := (le_div_iff₀ hRsq_pos).mp hmem2.1
              have hnum_hi : u * (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / τ ^ 2) ≤ u_hi * (2 * 2 / (3 / 4) ^ 2) := by
                have hτ2 : (3 / 4 : ℝ) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (by norm_num) hτ_lo 2
                have hprod : ((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) ≤ 2 * 2 := by gcongr
                have hdiv : ((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / τ ^ 2 ≤ 2 * 2 / (3 / 4) ^ 2 :=
                  div_le_div₀ (by positivity) hprod (by positivity) hτ2
                exact mul_le_mul hu_mem.2 hdiv (by positivity) (by unfold u_hi; positivity)
              have heq : u_hi * (2 * 2 / (3 / 4) ^ 2) / (d * Real.exp (-8)) = prodXiMax ^ 2 := by
                unfold u_hi prodXiMax
                rw [Real.exp_neg, mul_pow, ← Real.exp_nat_mul]
                field_simp [hd.ne', (Real.exp_pos 8).ne']
                rw [show (2 : ℕ) * (8 : ℝ) = 8 + 8 by norm_num, Real.exp_add]; ring
              rw [← heq, le_div_iff₀ (by positivity)]; linarith
            have hξ_mem : ξ ∈ Set.Icc (-prodXiMax) prodXiMax := by
              refine abs_le.mp ?_
              have hsq : ξ ^ 2 ≤ prodXiMax ^ 2 := (le_add_of_nonneg_right (sq_nonneg (α * u))).trans hRsq_hi
              exact abs_le_of_sq_le_sq hsq prodXiMax_pos.le
            rw [Set.indicator_of_mem hξ_mem]
            unfold term; dsimp only; rw [ite_eq_left hRsq_lo]
            rw [hD_eq]; unfold V scaledPoincareProfile; rw [harg1, harg2]
            have hjac := jac_eq hCy_pos hCx_pos hu hτ_pos hRsq_pos
            have hph1 := phase_eq_1 (f₁ := f₁) (m₁ := m₁) (ε := ε) (ξ := ξ) hd_sR hF_pos hM_pos hcR hQ'
            have hph2 := phase_eq_2 (f₂ := f₂) (m₂ := m₂) (ε := ε) (ξ := ξ) hd_sR hF_pos hM_pos hcR hQ' hτ_pos hRsq_pos
            change _ * (_ * _ * (cuspPhase (ε * ((d_s * f₂ * m₂ : ℕ) : ℤ))
                ((((c : ℝ) * (d_s : ℝ) * Q')⁻¹ * ξ) / (τ ^ 2 * Rsq))) *
              cuspPhase (ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ * ξ)) = _
            rw [hph1, hph2]
            change _ = ((Cx⁻¹ * u⁻¹ * (τ * Real.sqrt Rsq)⁻¹ : ℝ) : ℂ) * _
            rw [← hjac, Complex.ofReal_mul]; ring
          · have hF2_0 : F_p (u * (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / τ ^ 2) / Rsq) = 0 := hF_supp _ hmem2
            have hlhs0 : V (d_s * f₂ * m₂) ((Cy⁻¹ * u) / (((c * d_s * q' : ℕ) : ℝ) ^ 2 * ((Cx⁻¹ * ξ) ^ 2 + (Cy⁻¹ * u) ^ 2))) = 0 := by
              rw [hD_eq]; unfold V scaledPoincareProfile; rw [harg2, hF2_0, mul_zero]
            have hrhs0 : Set.indicator (Set.Icc (-prodXiMax) prodXiMax) (term f₁ m₁ f₂ m₂ u) ξ = 0 := by
              by_cases hξ : ξ ∈ Set.Icc (-prodXiMax) prodXiMax
              · rw [Set.indicator_of_mem hξ]; unfold term; dsimp only; split_ifs
                · rw [hF2_0]; ring
                · rfl
              · rw [Set.indicator_of_notMem hξ]
            dsimp only
            rw [hlhs0, zero_mul, zero_mul, mul_zero, hrhs0]
        · rw [ite_eq_right hu_mem]
          have hnot1 : u * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M) ∉ Set.Icc (d * Real.exp (-8)) (d * Real.exp 8) := by
            intro hmem1
            apply hu_mem
            have hx1_lo : (1 / 2 : ℝ) ≤ (f₁ : ℝ) / F := (le_div_iff₀ hF_pos).mpr (by linarith [hf₁.1])
            have hx1_hi : (f₁ : ℝ) / F ≤ 2 := (div_le_iff₀ hF_pos).mpr (by linarith [hf₁.2])
            have hy1_lo : (1 / 2 : ℝ) ≤ (m₁ : ℝ) / M := (le_div_iff₀ hM_pos).mpr (by linarith [hm₁.1])
            have hy1_hi : (m₁ : ℝ) / M ≤ 2 := (div_le_iff₀ hM_pos).mpr (by linarith [hm₁.2])
            constructor
            · have h1 : u * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M) ≤ u * 2 * 2 := by gcongr
              unfold u_lo; linarith [hmem1.1]
            · have h1 : u * (1 / 2) * (1 / 2) ≤ u * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M) := by gcongr
              unfold u_hi; linarith [hmem1.2]
          have hV1_0 : V (d_s * f₁ * m₁) (Cy⁻¹ * u) = 0 := by
            unfold V scaledPoincareProfile; rw [harg1, hF_supp _ hnot1, mul_zero]
          rw [hV1_0, mul_zero, zero_mul, mul_zero, mul_zero, mul_zero]
      -- Pull outer constants into `∫ u in Ioi 0` and apply `hinner_u`.
      have hpull_u :
          conj (Φ (f₁ : ℝ)) * conj (W (m₁ : ℝ)) * Φ (f₂ : ℝ) * W (m₂ : ℝ) *
            (kloostermanSum (c * d_s * q')
              ((-(ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
              ((-(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q')) *
            (((Cy⁻¹ : ℝ) : ℂ) * ∫ u in Set.Ioi (0 : ℝ),
              ((((Cy⁻¹ * u : ℝ) : ℂ) ^ 2)⁻¹) * V (d_s * f₁ * m₁) (Cy⁻¹ * u) *
                ∫ x : ℝ, V (d_s * f₂ * m₂) ((Cy⁻¹ * u) / (((c * d_s * q' : ℕ) : ℝ) ^ 2 * (x ^ 2 + (Cy⁻¹ * u) ^ 2))) *
                  cuspPhase (ε * ((d_s * f₂ * m₂ : ℕ) : ℤ))
                    (x / (((c * d_s * q' : ℕ) : ℝ) ^ 2 * (x ^ 2 + (Cy⁻¹ * u) ^ 2))) *
                  cuspPhase (ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) x)) =
          ∫ u in Set.Ioi (0 : ℝ),
            conj (Φ (f₁ : ℝ)) * conj (W (m₁ : ℝ)) * Φ (f₂ : ℝ) * W (m₂ : ℝ) *
              (kloostermanSum (c * d_s * q')
                ((-(ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
                ((-(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q')) *
              (((Cy⁻¹ : ℝ) : ℂ) * (((((Cy⁻¹ * u : ℝ) : ℂ) ^ 2)⁻¹) * V (d_s * f₁ * m₁) (Cy⁻¹ * u) *
                ∫ x : ℝ, V (d_s * f₂ * m₂) ((Cy⁻¹ * u) / (((c * d_s * q' : ℕ) : ℝ) ^ 2 * (x ^ 2 + (Cy⁻¹ * u) ^ 2))) *
                  cuspPhase (ε * ((d_s * f₂ * m₂ : ℕ) : ℤ))
                    (x / (((c * d_s * q' : ℕ) : ℝ) ^ 2 * (x ^ 2 + (Cy⁻¹ * u) ^ 2))) *
                  cuspPhase (ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) x))) := by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      rw [hpull_u]
      have hcongr := setIntegral_congr_fun (μ := volume) (measurableSet_Ioi (a := (0 : ℝ))) fun u hu => hinner_u u hu
      rw [hcongr]
      have hsub : Set.Icc u_lo u_hi ⊆ Set.Ioi (0 : ℝ) := fun u hu => hu_lo_pos.trans_le hu.1
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      by_cases hu2 : u ∈ Set.Icc u_lo u_hi
      · rw [Set.indicator_of_mem (hsub hu2), Set.indicator_of_mem hu2, ite_eq_left hu2]
      · rw [Set.indicator_of_notMem hu2]
        by_cases hu1 : u ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hu1, ite_eq_right hu2]
        · rw [Set.indicator_of_notMem hu1]
    · have hzero_coef : conj (Φ (f₁ : ℝ)) * conj (W (m₁ : ℝ)) * Φ (f₂ : ℝ) * W (m₂ : ℝ) = 0 := by
        by_cases h1 : (f₁ : ℝ) ∈ Set.Icc (F / 2) (2 * F)
        · by_cases h2 : (m₁ : ℝ) ∈ Set.Icc (M / 2) (2 * M)
          · by_cases h3 : (f₂ : ℝ) ∈ Set.Icc (F / 2) (2 * F)
            · have h4 : (m₂ : ℝ) ∉ Set.Icc (M / 2) (2 * M) := fun h => hact ⟨h1, h2, h3, h⟩
              rw [hW_supp _ h4, mul_zero]
            · rw [hΦ_supp _ h3, mul_zero, zero_mul]
          · rw [hW_supp _ h2, map_zero, mul_zero, zero_mul, zero_mul]
        · rw [hΦ_supp _ h1, map_zero, zero_mul, zero_mul, zero_mul]
      rw [hzero_coef, zero_mul]
      symm
      refine setIntegral_eq_zero_of_forall_eq_zero fun u _ =>
        setIntegral_eq_zero_of_forall_eq_zero fun ξ _ => ?_
      unfold term; dsimp only; split_ifs
      · rw [hzero_coef]; ring
      · rfl
  simp_rw [hterm_eq]
  -- Swap finite sums `(f₁, m₁, f₂, m₂)` inside `∫ u in Icc u_lo u_hi, ∫ ξ in Icc (-prodXiMax) prodXiMax`.
  have hterm_int_u (f₁ m₁ f₂ m₂ : ℕ) :
      IntegrableOn (fun u => ∫ ξ in Set.Icc (-prodXiMax) prodXiMax, term f₁ m₁ f₂ m₂ u ξ)
        (Set.Icc u_lo u_hi) := by
    -- `term` is continuous on the closed set `prodRsqMin ≤ Rsq` inside the compact rectangle, hence bounded measurable!
    let base (p : ℝ × ℝ) : ℂ :=
      let Rsq := p.2 ^ 2 + (α * p.1) ^ 2
      ((((c : ℝ) * (d_s : ℝ) * Q')⁻¹ * p.1⁻¹ * (τ * Real.sqrt Rsq)⁻¹ : ℝ) : ℂ) *
        (conj (Φ (f₁ : ℝ)) * conj (W (m₁ : ℝ)) * Φ (f₂ : ℝ) * W (m₂ : ℝ) *
        F_p (p.1 * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M)) *
        F_p (p.1 * (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / τ ^ 2) / Rsq) *
        Complex.exp (2 * ↑Real.pi * Complex.I *
          (((ε : ℝ) * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) * p.2 : ℝ) : ℂ)) *
        Complex.exp (2 * ↑Real.pi * Complex.I *
          (((ε : ℝ) * ((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) * (p.2 / (τ ^ 2 * Rsq)) : ℝ) : ℂ)) *
        kloostermanSum (c * d_s * q')
          ((-(ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
          ((-(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q')))
    have hRsq_ne : ∀ p ∈ Set.Icc u_lo u_hi ×ˢ Set.Icc (-prodXiMax) prodXiMax,
        p.2 ^ 2 + (α * p.1) ^ 2 ≠ 0 := fun p hp => by
      have h1 : 0 < p.1 := hu_lo_pos.trans_le hp.1.1; positivity
    have hRsq_cont : ContinuousOn (fun p : ℝ × ℝ => p.2 ^ 2 + (α * p.1) ^ 2)
        (Set.Icc u_lo u_hi ×ˢ Set.Icc (-prodXiMax) prodXiMax) :=
      (continuousOn_snd.pow 2).add ((continuousOn_const.mul continuousOn_fst).pow 2)
    have hbase_cont : ContinuousOn base (Set.Icc u_lo u_hi ×ˢ Set.Icc (-prodXiMax) prodXiMax) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ * p.1⁻¹ *
          (τ * Real.sqrt (p.2 ^ 2 + (α * p.1) ^ 2))⁻¹ : ℝ))
          (Set.Icc u_lo u_hi ×ˢ Set.Icc (-prodXiMax) prodXiMax) := by
        have hfst_inv : ContinuousOn (fun p : ℝ × ℝ => p.1⁻¹)
            (Set.Icc u_lo u_hi ×ˢ Set.Icc (-prodXiMax) prodXiMax) :=
          continuousOn_fst.inv₀ fun p hp => (hu_lo_pos.trans_le hp.1.1).ne'
        refine (continuousOn_const.mul hfst_inv).mul ?_
        exact (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hRsq_cont)).inv₀ fun p hp =>
          mul_ne_zero hτ_pos.ne' (Real.sqrt_ne_zero'.mpr (by have := hu_lo_pos.trans_le hp.1.1; positivity))
      have h2 : ContinuousOn (fun p : ℝ × ℝ => F_p (p.1 * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M)))
          (Set.Icc u_lo u_hi ×ˢ Set.Icc (-prodXiMax) prodXiMax) :=
        hF_cont.comp_continuousOn ((continuousOn_fst.mul continuousOn_const).mul continuousOn_const)
      have h3 : ContinuousOn (fun p : ℝ × ℝ => F_p (p.1 * (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / τ ^ 2) /
            (p.2 ^ 2 + (α * p.1) ^ 2))) (Set.Icc u_lo u_hi ×ˢ Set.Icc (-prodXiMax) prodXiMax) :=
        hF_cont.comp_continuousOn ((continuousOn_fst.mul continuousOn_const).div hRsq_cont hRsq_ne)
      have h4 : ContinuousOn (fun p : ℝ × ℝ => Complex.exp (2 * ↑Real.pi * Complex.I *
            (((ε : ℝ) * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) * p.2 : ℝ) : ℂ)))
          (Set.Icc u_lo u_hi ×ˢ Set.Icc (-prodXiMax) prodXiMax) :=
        Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul continuousOn_snd)))
      have h5 : ContinuousOn (fun p : ℝ × ℝ => Complex.exp (2 * ↑Real.pi * Complex.I *
            (((ε : ℝ) * ((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) *
              (p.2 / (τ ^ 2 * (p.2 ^ 2 + (α * p.1) ^ 2))) : ℝ) : ℂ)))
          (Set.Icc u_lo u_hi ×ˢ Set.Icc (-prodXiMax) prodXiMax) :=
        Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
            (continuousOn_snd.div (continuousOn_const.mul hRsq_cont) fun p hp =>
              mul_ne_zero (pow_ne_zero 2 hτ_pos.ne') (hRsq_ne p hp)))))
      exact (Complex.continuous_ofReal.comp_continuousOn h1).mul
        (((((continuousOn_const.mul h2).mul h3).mul h4).mul h5).mul continuousOn_const)
    have hset_meas : MeasurableSet {p : ℝ × ℝ | prodRsqMin ≤ p.2 ^ 2 + (α * p.1) ^ 2} :=
      isClosed_le continuous_const ((continuous_snd.pow 2).add ((continuous_const.mul continuous_fst).pow 2))
        |>.measurableSet
    have hprod_int : Integrable (fun p : ℝ × ℝ => term f₁ m₁ f₂ m₂ p.1 p.2)
        ((volume.restrict (Set.Icc u_lo u_hi)).prod (volume.restrict (Set.Icc (-prodXiMax) prodXiMax))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hbi : IntegrableOn base (Set.Icc u_lo u_hi ×ˢ Set.Icc (-prodXiMax) prodXiMax) :=
        hbase_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have heq : (fun p : ℝ × ℝ => term f₁ m₁ f₂ m₂ p.1 p.2) =
          Set.indicator {p : ℝ × ℝ | prodRsqMin ≤ p.2 ^ 2 + (α * p.1) ^ 2} base := by
        funext p; unfold term base Set.indicator; rfl
      rw [heq]; exact hbi.indicator hset_meas
    exact hprod_int.integral_prod_left
  have hterm_int_ξ (f₁ m₁ f₂ m₂ : ℕ) (u : ℝ) (hu : u ∈ Set.Icc u_lo u_hi) :
      IntegrableOn (fun ξ => term f₁ m₁ f₂ m₂ u ξ) (Set.Icc (-prodXiMax) prodXiMax) := by
    have hu_pos : 0 < u := hu_lo_pos.trans_le hu.1
    let baseξ (ξ : ℝ) : ℂ :=
      let Rsq := ξ ^ 2 + (α * u) ^ 2
      ((((c : ℝ) * (d_s : ℝ) * Q')⁻¹ * u⁻¹ * (τ * Real.sqrt Rsq)⁻¹ : ℝ) : ℂ) *
        (conj (Φ (f₁ : ℝ)) * conj (W (m₁ : ℝ)) * Φ (f₂ : ℝ) * W (m₂ : ℝ) *
        F_p (u * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M)) *
        F_p (u * (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / τ ^ 2) / Rsq) *
        Complex.exp (2 * ↑Real.pi * Complex.I *
          (((ε : ℝ) * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) * ξ : ℝ) : ℂ)) *
        Complex.exp (2 * ↑Real.pi * Complex.I *
          (((ε : ℝ) * ((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) * (ξ / (τ ^ 2 * Rsq)) : ℝ) : ℂ)) *
        kloostermanSum (c * d_s * q')
          ((-(ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
          ((-(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q')))
    have hbase_cont : Continuous baseξ := by
      have hR_ne (ξ : ℝ) : ξ ^ 2 + (α * u) ^ 2 ≠ 0 := by positivity
      have hR_c : Continuous (fun ξ : ℝ => ξ ^ 2 + (α * u) ^ 2) := (continuous_id.pow 2).add continuous_const
      have h1 : Continuous (fun ξ : ℝ => (((c : ℝ) * (d_s : ℝ) * Q')⁻¹ * u⁻¹ *
          (τ * Real.sqrt (ξ ^ 2 + (α * u) ^ 2))⁻¹ : ℝ)) :=
        continuous_const.mul ((continuous_const.mul (Real.continuous_sqrt.comp hR_c)).inv₀ fun ξ =>
          mul_ne_zero hτ_pos.ne' (Real.sqrt_ne_zero'.mpr (by positivity)))
      have h3 : Continuous (fun ξ : ℝ => F_p (u * (((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) / τ ^ 2) /
            (ξ ^ 2 + (α * u) ^ 2))) := hF_cont.comp (continuous_const.div hR_c hR_ne)
      have h4 : Continuous (fun ξ : ℝ => Complex.exp (2 * ↑Real.pi * Complex.I *
            (((ε : ℝ) * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) * ξ : ℝ) : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
      have h5 : Continuous (fun ξ : ℝ => Complex.exp (2 * ↑Real.pi * Complex.I *
            (((ε : ℝ) * ((f₂ : ℝ) / F) * ((m₂ : ℝ) / M) * (F * M / ((c : ℝ) * Q')) *
              (ξ / (τ ^ 2 * (ξ ^ 2 + (α * u) ^ 2))) : ℝ) : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul
            (continuous_id.div (continuous_const.mul hR_c) fun ξ =>
              mul_ne_zero (pow_ne_zero 2 hτ_pos.ne') (hR_ne ξ)))))
      exact (Complex.continuous_ofReal.comp h1).mul
        ((((continuous_const.mul h3).mul h4).mul h5).mul continuous_const)
    have hset_meas : MeasurableSet {ξ : ℝ | prodRsqMin ≤ ξ ^ 2 + (α * u) ^ 2} :=
      (isClosed_le continuous_const ((continuous_id.pow 2).add continuous_const)).measurableSet
    have heq : (fun ξ => term f₁ m₁ f₂ m₂ u ξ) =
        Set.indicator {ξ : ℝ | prodRsqMin ≤ ξ ^ 2 + (α * u) ^ 2} baseξ := by
      funext ξ; unfold term baseξ Set.indicator; rfl
    rw [heq]; exact hbase_cont.integrableOn_Icc.indicator hset_meas
  have hsum_u :
      (∑ f₁ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          ∫ u in Set.Icc u_lo u_hi, ∫ ξ in Set.Icc (-prodXiMax) prodXiMax, term f₁ m₁ f₂ m₂ u ξ) =
      ∫ u in Set.Icc u_lo u_hi,
        ∑ f₁ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
            ∫ ξ in Set.Icc (-prodXiMax) prodXiMax, term f₁ m₁ f₂ m₂ u ξ := by
    have h4 (f₁ m₁ f₂ : ℕ) :
        (∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ∫ u in Set.Icc u_lo u_hi,
          ∫ ξ in Set.Icc (-prodXiMax) prodXiMax, term f₁ m₁ f₂ m₂ u ξ) =
        ∫ u in Set.Icc u_lo u_hi, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          ∫ ξ in Set.Icc (-prodXiMax) prodXiMax, term f₁ m₁ f₂ m₂ u ξ :=
      (integral_finsetSum _ fun m₂ _ => hterm_int_u f₁ m₁ f₂ m₂).symm
    have h3 (f₁ m₁ : ℕ) :
        (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∫ u in Set.Icc u_lo u_hi, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          ∫ ξ in Set.Icc (-prodXiMax) prodXiMax, term f₁ m₁ f₂ m₂ u ξ) =
        ∫ u in Set.Icc u_lo u_hi, ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          ∫ ξ in Set.Icc (-prodXiMax) prodXiMax, term f₁ m₁ f₂ m₂ u ξ :=
      (integral_finsetSum _ fun f₂ _ => integrable_finsetSum _ fun m₂ _ => hterm_int_u f₁ m₁ f₂ m₂).symm
    have h2 (f₁ : ℕ) :
        (∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ∫ u in Set.Icc u_lo u_hi, ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊,
          ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ∫ ξ in Set.Icc (-prodXiMax) prodXiMax, term f₁ m₁ f₂ m₂ u ξ) =
        ∫ u in Set.Icc u_lo u_hi, ∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊,
          ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ∫ ξ in Set.Icc (-prodXiMax) prodXiMax, term f₁ m₁ f₂ m₂ u ξ :=
      (integral_finsetSum _ fun m₁ _ => integrable_finsetSum _ fun f₂ _ =>
        integrable_finsetSum _ fun m₂ _ => hterm_int_u f₁ m₁ f₂ m₂).symm
    simp_rw [h4, h3, h2]
    exact (integral_finsetSum _ fun f₁ _ => integrable_finsetSum _ fun m₁ _ =>
      integrable_finsetSum _ fun f₂ _ => integrable_finsetSum _ fun m₂ _ => hterm_int_u f₁ m₁ f₂ m₂).symm
  rw [hsum_u]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  have hsum_ξ :
      (∑ f₁ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          ∫ ξ in Set.Icc (-prodXiMax) prodXiMax, term f₁ m₁ f₂ m₂ u ξ) =
      ∫ ξ in Set.Icc (-prodXiMax) prodXiMax,
        ∑ f₁ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, term f₁ m₁ f₂ m₂ u ξ := by
    have h4 (f₁ m₁ f₂ : ℕ) :
        (∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ∫ ξ in Set.Icc (-prodXiMax) prodXiMax, term f₁ m₁ f₂ m₂ u ξ) =
        ∫ ξ in Set.Icc (-prodXiMax) prodXiMax, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, term f₁ m₁ f₂ m₂ u ξ :=
      (integral_finsetSum _ fun m₂ _ => hterm_int_ξ f₁ m₁ f₂ m₂ u hu).symm
    have h3 (f₁ m₁ : ℕ) :
        (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∫ ξ in Set.Icc (-prodXiMax) prodXiMax,
          ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, term f₁ m₁ f₂ m₂ u ξ) =
        ∫ ξ in Set.Icc (-prodXiMax) prodXiMax, ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊,
          ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, term f₁ m₁ f₂ m₂ u ξ :=
      (integral_finsetSum _ fun f₂ _ => integrable_finsetSum _ fun m₂ _ => hterm_int_ξ f₁ m₁ f₂ m₂ u hu).symm
    have h2 (f₁ : ℕ) :
        (∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ∫ ξ in Set.Icc (-prodXiMax) prodXiMax,
          ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, term f₁ m₁ f₂ m₂ u ξ) =
        ∫ ξ in Set.Icc (-prodXiMax) prodXiMax, ∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, term f₁ m₁ f₂ m₂ u ξ :=
      (integral_finsetSum _ fun m₁ _ => integrable_finsetSum _ fun f₂ _ =>
        integrable_finsetSum _ fun m₂ _ => hterm_int_ξ f₁ m₁ f₂ m₂ u hu).symm
    simp_rw [h4, h3, h2]
    exact (integral_finsetSum _ fun f₁ _ => integrable_finsetSum _ fun m₁ _ =>
      integrable_finsetSum _ fun f₂ _ => integrable_finsetSum _ fun m₂ _ => hterm_int_ξ f₁ m₁ f₂ m₂ u hu).symm
  rw [hsum_ξ]
  refine setIntegral_congr_fun measurableSet_Icc fun ξ _ => ?_
  unfold prodOffIntegrand term; dsimp only
  split_ifs
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f₂ _ => ?_
    rw [Finset.mul_sum]
  · simp

end Bfi47Spec.Watt
end
