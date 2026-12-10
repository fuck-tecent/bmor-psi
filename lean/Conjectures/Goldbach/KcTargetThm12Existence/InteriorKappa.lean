import Conjectures.Goldbach.KcTargetThm12Existence.InteriorComparison

/- Adapted from zicanc, KcTargetThm12Asymptotic/MainTerm.lean,
   verified at d0eb482f7 (Apache-2.0). -/

namespace KcSieveInterior

open Filter Finset
open scoped Topology

noncomputable def mainTerm_twinF (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

/-- The twin prime constant, the infinite product in `SN`. -/
noncomputable def mainTerm_C2 : ℝ := ∏' p : ℕ, mainTerm_twinF p

theorem mainTerm_twinF_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    mainTerm_twinF p = tw p := by
  unfold mainTerm_twinF tw
  rw [ite_eq_left (And.intro hp hp2)]

theorem mainTerm_twinF_of_not {p : ℕ} (h : ¬ (p.Prime ∧ 2 < p)) : mainTerm_twinF p = 1 := by
  unfold mainTerm_twinF
  rw [ite_eq_right h]

theorem mainTerm_twinF_lower (p : ℕ) : 3 / 4 ≤ mainTerm_twinF p := by
  unfold mainTerm_twinF
  split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have h1 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h2 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  · norm_num

theorem mainTerm_twinF_pos (p : ℕ) : 0 < mainTerm_twinF p :=
  lt_of_lt_of_le (by norm_num) (mainTerm_twinF_lower p)

theorem mainTerm_twinF_le_one (p : ℕ) : mainTerm_twinF p ≤ 1 := by
  unfold mainTerm_twinF
  split_ifs with h
  · have h0 : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    linarith
  · exact le_rfl

theorem mainTerm_abs_log_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 4) :
    |Real.log (1 - u)| ≤ 2 * u := by
  have h1mu_pos : 0 < 1 - u := by linarith
  have hlog_neg : Real.log (1 - u) ≤ 0 := Real.log_nonpos h1mu_pos.le (by linarith)
  rw [abs_of_nonpos hlog_neg]
  have hinv_le : -Real.log (1 - u) ≤ (1 - u)⁻¹ - 1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1mu_pos)
  have hfrac_le : (1 - u)⁻¹ - 1 ≤ 2 * u := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀' h1mu_pos]
    nlinarith
  linarith

theorem mainTerm_summable_log_twinF :
    Summable (fun p : ℕ => Real.log (mainTerm_twinF p)) := by
  have hdom : Summable (fun p : ℕ => (8 : ℝ) * (1 / (p : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 8
  refine Summable.of_norm_bounded hdom fun p => ?_
  show ‖Real.log (mainTerm_twinF p)‖ ≤ (8 : ℝ) * (1 / (p : ℝ) ^ 2)
  unfold mainTerm_twinF
  split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have hp1 : 0 < (p : ℝ) - 1 := by linarith
    have hppos : 0 < (p : ℝ) := by linarith
    have hsq : 0 < ((p : ℝ) - 1) ^ 2 := pow_pos hp1 2
    have hu0 : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    have hu_le : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hsq (by norm_num)]; nlinarith
    have h2u_le : 2 * (1 / ((p : ℝ) - 1) ^ 2) ≤ 8 * (1 / (p : ℝ) ^ 2) := by
      rw [mul_one_div, mul_one_div, div_le_div_iff₀ hsq (pow_pos hppos 2)]
      nlinarith
    rw [Real.norm_eq_abs]
    exact le_trans (mainTerm_abs_log_le hu0 hu_le) h2u_le
  · rw [Real.log_one, norm_zero]; positivity

theorem mainTerm_twin_multipliable : Multipliable mainTerm_twinF :=
  Real.multipliable_of_summable_log mainTerm_twinF_pos mainTerm_summable_log_twinF

theorem mainTerm_twin_hasProd : HasProd mainTerm_twinF mainTerm_C2 :=
  mainTerm_twin_multipliable.hasProd

theorem mainTerm_C2_pos : 0 < mainTerm_C2 :=
  lt_of_lt_of_eq (Real.exp_pos _)
    (Real.rexp_tsum_eq_tprod mainTerm_twinF_pos mainTerm_summable_log_twinF)

/-- The model factor has a uniform positive lower bound, independently of the
roughness parameter. No asymptotic for the singular series is required. -/
theorem kappa_uniform_lower : ∃ c : ℝ, 0 < c ∧ ∀ ζ : ℝ, ∀ N : ℕ, Even N → c ≤ kappa ζ N := by
  refine ⟨mainTerm_C2, mainTerm_C2_pos, fun ζ N hev => ?_⟩
  let s := PN ζ N
  have hf : mainTerm_C2 ≤ ∏ p ∈ s, mainTerm_twinF p := by
    refine le_of_tendsto mainTerm_twin_hasProd ?_
    exact eventually_atTop.mpr ⟨s, fun t hst =>
      Finset.prod_le_prod_of_subset_of_le_one₀ hst
        (fun p _ => (mainTerm_twinF_pos p).le) (fun p _ _ => mainTerm_twinF_le_one p)⟩
  have hft : (∏ p ∈ s, mainTerm_twinF p) = ∏ p ∈ s, tw p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hpr, hnd, _⟩ := (compare_mem_PN N p).mp hp
    exact mainTerm_twinF_prime hpr (compare_three_le N p hev hpr hnd)
  have hρ : 1 ≤ ∏ p ∈ N.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    refine Finset.one_le_prod₀ fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact (one_le_div (by linarith)).mpr (by linarith)
  have htw : 0 ≤ ∏ p ∈ s, tw p := mainTerm_C2_pos.le.trans (hf.trans_eq hft)
  exact (hf.trans_eq hft).trans (le_mul_of_one_le_right htw hρ)

end KcSieveInterior
