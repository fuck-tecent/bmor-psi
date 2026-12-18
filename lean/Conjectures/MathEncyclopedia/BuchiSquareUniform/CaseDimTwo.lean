import Conjectures.MathEncyclopedia.BuchiSquareUniform.GlobalFieldHelpers

noncomputable section

open MeasureTheory Module Filter
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence

namespace BuchiSquareUniform

section CaseDimTwo

variable {K V : Type} [Field K] [CharZero K] [MeasurableSpace V]

private lemma der_eq_zero_of_alg (D : Derivation ℚ K K) {z : K} (hz : IsAlgebraic ℚ z) :
    D z = 0 := by
  have h1 : KaehlerDifferential.D ℚ K z = 0 := Fields.D_eq_zero.mpr hz
  rw [← GloballyValuedField.pair_D D z, h1, map_zero]

private lemma der_inv_apply (D : Derivation ℚ K K) {z : K} (hz : z ≠ 0) :
    D z⁻¹ = -(z⁻¹ ^ 2) * D z := by
  have hprod : D (z * z⁻¹) = 0 := by rw [mul_inv_cancel₀ hz, D.map_one_eq_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hprod
  have : z * D z⁻¹ = -(z⁻¹ * D z) := eq_neg_of_add_eq_zero_left (by linear_combination hprod)
  calc D z⁻¹ = z⁻¹ * (z * D z⁻¹) := by field_simp [hz]
    _ = z⁻¹ * -(z⁻¹ * D z) := by rw [this]
    _ = -(z⁻¹ ^ 2) * D z := by ring

theorem contradiction_dimTwo
    {G : GloballyValuedField K V} {τ : V → ℝ}
    {m : AdelicMetric G (Derivation ℚ K K)}
    [FiniteDimensional K (Derivation ℚ K K)]
    (hm : m.Good) (hmin : m.MinGE 0)
    (hball : ∀ᵐ v ∂G.μ, ∀ D c, m v D ≤ c ↔
      ∀ x : K, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (D x / x) ≤ c)
    {X A : K} {Y : Fin 26 → K}
    (hY : ∀ n : Fin 26, Y n ^ 2 = (X + (n : K)) ^ 2 + A)
    (htb : IsTranscendenceBasis ℚ ![X, A])
    {n₀ : Fin 26} (hpos : 0 < heightG G (Y n₀)) :
    False := by
  classical
  let b : Basis (Fin 2) K (Derivation ℚ K K) := derivationBasisOfTranscendenceBasis htb
  set DX : Derivation ℚ K K := b 0
  set DA : Derivation ℚ K K := b 1
  have hDXX : DX X = 1 := by simpa [b, DX] using derivationBasisOfTranscendenceBasis_apply htb 0 0
  have hDXA : DX A = 0 := by simpa [b, DX] using derivationBasisOfTranscendenceBasis_apply htb 0 1
  have hDAX : DA X = 0 := by simpa [b, DA] using derivationBasisOfTranscendenceBasis_apply htb 1 0
  have hDAA : DA A = 1 := by simpa [b, DA] using derivationBasisOfTranscendenceBasis_apply htb 1 1
  have hY_ne : ∀ n : Fin 26, Y n ≠ 0 := by
    intro n h0
    have h1 := hY n
    rw [h0, zero_pow (by decide)] at h1
    have h2 : DA (0 : K) = DA ((X + (n : K)) ^ 2 + A) := by
      rw [← h1]
    rw [map_zero, map_add, sq, Derivation.leibniz, smul_eq_mul, map_add, hDAX,
      der_eq_zero_of_alg DA (isAlgebraic_natCast (R := ℚ) n.val), add_zero, mul_zero, add_zero,
      hDAA, zero_add] at h2
    exact zero_ne_one h2
  have hDXY : ∀ n : Fin 26, DX (Y n) = (X + (n : K)) / Y n := by
    intro n
    have h1 : DX (Y n ^ 2) = DX ((X + (n : K)) ^ 2 + A) := congrArg DX (hY n)
    rw [sq, Derivation.leibniz, smul_eq_mul, map_add, sq, Derivation.leibniz,
      smul_eq_mul, map_add, hDXX,
      der_eq_zero_of_alg DX (isAlgebraic_natCast (R := ℚ) n.val), add_zero, hDXA, add_zero] at h1
    have h2 : 2 * Y n * DX (Y n) = 2 * (X + (n : K)) := by linear_combination h1
    field_simp [hY_ne n]
    linear_combination h2 / 2
  have hDAY : ∀ n : Fin 26, DA (Y n) = 1 / (2 * Y n) := by
    intro n
    have h1 : DA (Y n ^ 2) = DA ((X + (n : K)) ^ 2 + A) := congrArg DA (hY n)
    rw [sq, Derivation.leibniz, smul_eq_mul, map_add, sq, Derivation.leibniz,
      smul_eq_mul, map_add, hDAX,
      der_eq_zero_of_alg DA (isAlgebraic_natCast (R := ℚ) n.val), add_zero, mul_zero, add_zero, hDAA] at h1
    have h2 : 2 * Y n * DA (Y n) = 1 := by linear_combination h1
    field_simp [hY_ne n]
    linear_combination h2
  have hpt : ∀ᵐ v ∂G.μ,
      ∑ n : Fin 26, logNeg G (Y n) v ≤
        6 * logM G X A v + Real.log ((m v).det b) := by
    filter_upwards [G.ae_rat, hball, hm.ae_det_pos b] with v hrat hv hdetpos
    set M := Mval G X A v
    have hM1 : 1 ≤ M := Mval_ge_one G X A v
    have hMpos : 0 < M := Mval_pos G X A v
    have h2 : G.abs v (2 : K) = 1 := by simpa using hrat 2 (by norm_num)
    let zX : K := if G.abs v X ≤ 1 then X else X⁻¹
    have hzX_le : G.abs v zX ≤ 1 := by
      dsimp only [zX]
      split_ifs with hX
      · exact hX
      · rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_ge hX)
    have hDAzX : DA zX = 0 := by
      dsimp only [zX]
      split_ifs with hX
      · exact hDAX
      · have hX0 : X ≠ 0 := by intro h0; rw [h0, map_zero] at hX; exact hX zero_le_one
        rw [der_inv_apply DA hX0, hDAX, mul_zero]
    have hDXzX_ge : M⁻¹ ^ 2 ≤ G.abs v (DX zX) := by
      dsimp only [zX]
      split_ifs with hX
      · rw [hDXX, map_one]; exact pow_le_one₀ (inv_nonneg.mpr hMpos.le) (inv_le_one_of_one_le₀ hM1)
      · have hXgt : 1 < G.abs v X := lt_of_not_ge hX
        have hX0 : X ≠ 0 := by intro h0; rw [h0, map_zero] at hXgt; linarith
        rw [der_inv_apply DX hX0, hDXX, mul_one, AbsoluteValue.map_neg, map_pow, map_inv₀]
        exact pow_le_pow_left₀ (inv_nonneg.mpr hMpos.le)
          (inv_anti₀ (zero_lt_one.trans hXgt) (abs_X_le_Mval G X A v)) 2
    let S := Finset.univ.filter fun n : Fin 26 => G.abs v (Y n) < 1
    have hsum_eq : ∑ n : Fin 26, logNeg G (Y n) v = ∑ n ∈ S, logNeg G (Y n) v := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun n _ hn => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hn
      exact logNeg_eq_zero_of_one_le G hn
    rw [hsum_eq]
    have hcard : S.card ≤ 2 := card_lt_one_le_two G hY hrat
    have hS_cases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hS_cases with hc0 | hc1 | hc2
    · rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty]
      let zA : K := if G.abs v A ≤ 1 then A else A⁻¹
      have hzA_le : G.abs v zA ≤ 1 := by
        dsimp only [zA]
        split_ifs with hA
        · exact hA
        · rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_ge hA)
      have hDAA_ge : M⁻¹ ^ 4 ≤ G.abs v (DA zA) := by
        dsimp only [zA]
        split_ifs with hA
        · rw [hDAA, map_one]; exact pow_le_one₀ (inv_nonneg.mpr hMpos.le) (inv_le_one_of_one_le₀ hM1)
        · have hAgt : 1 < G.abs v A := lt_of_not_ge hA
          have hA0 : A ≠ 0 := by intro h0; rw [h0, map_zero] at hAgt; linarith
          rw [der_inv_apply DA hA0, hDAA, mul_one, AbsoluteValue.map_neg, map_pow, map_inv₀]
          have hinv : M⁻¹ ^ 2 ≤ (G.abs v A)⁻¹ := by
            rw [inv_pow]
            exact inv_anti₀ (zero_lt_one.trans hAgt) (abs_A_le_Mval_sq G X A v)
          calc M⁻¹ ^ 4 = (M⁻¹ ^ 2) ^ 2 := by ring
            _ ≤ (G.abs v A)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
      have hjac := abs_jac_le_det G hv b hzX_le hzA_le
      change G.abs v (DX zX * DA zA - DA zX * DX zA) ≤ (m v).det b at hjac
      rw [hDAzX, zero_mul, sub_zero, map_mul] at hjac
      have hlow : M⁻¹ ^ 6 ≤ (m v).det b := by
        calc M⁻¹ ^ 6 = M⁻¹ ^ 2 * M⁻¹ ^ 4 := by ring
          _ ≤ G.abs v (DX zX) * G.abs v (DA zA) := mul_le_mul hDXzX_ge hDAA_ge
              (by positivity) ((G.abs v).nonneg _)
          _ ≤ (m v).det b := hjac
      have hlog := Real.log_le_log (by positivity) hlow
      rw [Real.log_pow, Real.log_inv, Nat.cast_ofNat, ← logM_eq_log_Mval] at hlog
      linarith
    · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hc1
      have hrm : r ∈ S := by rw [hr]; simp
      have hrlt : G.abs v (Y r) < 1 := (Finset.mem_filter.mp hrm).2
      rw [hr, Finset.sum_singleton, logNeg_eq_neg_log_of_lt_one G hrlt]
      have hjac := abs_jac_le_det G hv b hzX_le hrlt.le
      change G.abs v (DX zX * DA (Y r) - DA zX * DX (Y r)) ≤ (m v).det b at hjac
      rw [hDAzX, zero_mul, sub_zero, map_mul, hDAY r, map_div₀, map_one, map_mul, h2, one_mul] at hjac
      have hYpos : 0 < G.abs v (Y r) := (G.abs v).pos (hY_ne r)
      have hlow : M⁻¹ ^ 2 * (G.abs v (Y r))⁻¹ ≤ (m v).det b := by
        rw [one_div] at hjac
        exact (mul_le_mul_of_nonneg_right hDXzX_ge (inv_nonneg.mpr hYpos.le)).trans hjac
      have hlog := Real.log_le_log (by positivity) hlow
      rw [Real.log_mul (by positivity) (inv_pos.mpr hYpos).ne', Real.log_pow, Real.log_inv,
        Real.log_inv, Nat.cast_ofNat, ← logM_eq_log_Mval] at hlog
      linarith [logM_nonneg G X A v]
    · obtain ⟨r, s, hrs, hSrs⟩ := Finset.card_eq_two.mp hc2
      have hrm : r ∈ S := by rw [hSrs]; simp
      have hsm : s ∈ S := by rw [hSrs]; simp
      have hrlt : G.abs v (Y r) < 1 := (Finset.mem_filter.mp hrm).2
      have hslt : G.abs v (Y s) < 1 := (Finset.mem_filter.mp hsm).2
      rw [hSrs, Finset.sum_pair hrs,
        logNeg_eq_neg_log_of_lt_one G hrlt,
        logNeg_eq_neg_log_of_lt_one G hslt]
      have hjac := abs_jac_le_det G hv b hrlt.le hslt.le
      change G.abs v (DX (Y r) * DA (Y s) - DA (Y r) * DX (Y s)) ≤ (m v).det b at hjac
      have hid : DX (Y r) * DA (Y s) - DA (Y r) * DX (Y s) =
          ((((r.val : ℚ) - (s.val : ℚ)) / 2 : ℚ) : K) / (Y r * Y s) := by
        rw [hDXY r, hDAY s, hDAY r, hDXY s]
        push_cast
        field_simp [hY_ne r, hY_ne s]
        ring
      rw [hid, map_div₀, map_mul] at hjac
      have hcoeff : G.abs v (((((r.val : ℚ) - (s.val : ℚ)) / 2 : ℚ) : K)) = 1 := by
        refine hrat _ (div_ne_zero (sub_ne_zero.mpr ?_) (by norm_num))
        exact_mod_cast Fin.val_ne_of_ne hrs
      rw [hcoeff] at hjac
      have hYr_pos : 0 < G.abs v (Y r) := (G.abs v).pos (hY_ne r)
      have hYs_pos : 0 < G.abs v (Y s) := (G.abs v).pos (hY_ne s)
      have hlog := Real.log_le_log (by positivity) hjac
      rw [Real.log_div one_ne_zero (mul_pos hYr_pos hYs_pos).ne', Real.log_one, zero_sub,
        Real.log_mul hYr_pos.ne' hYs_pos.ne'] at hlog
      linarith [logM_nonneg G X A v]
  have hint := integral_mono_ae
    (integrable_finsetSum _ fun n _ => integrable_logNeg G (Y n))
    (((integrable_logM G X A).const_mul 6).add (hm.integrable_det b)) hpt
  simp only [Pi.add_apply] at hint
  rw [integral_finsetSum _ (fun n _ => integrable_logNeg G (Y n)),
    integral_add ((integrable_logM G X A).const_mul 6) (hm.integrable_det b),
    integral_const_mul] at hint
  have hdeg : ∫ v, Real.log ((m v).det b) ∂G.μ ≤ 0 := integral_log_det_le_zero hm hmin b
  have hsum_ge := twelve_mul_integral_logM_le_sum_logNeg G hY
  have hMpos := integral_logM_pos G hY hpos
  linarith

end CaseDimTwo

end BuchiSquareUniform
