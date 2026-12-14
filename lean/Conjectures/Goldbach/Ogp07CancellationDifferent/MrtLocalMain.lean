import Mathlib
import Conjectures.Goldbach.Ogp07CancellationDifferent.L1Interface
import Conjectures.Erdos.EpsMrtShortExponential

/-!
# MrtLocalMain: Wave 2 Track B Unconditional Deliverable (`MrtLocalU2Hyp`)

Bridges the verified unconditional `main` theorem
`OAI.TwoPointCorrelations.mrtShortExponentialInput` (via `Conjectures.Erdos.EpsMrtShortExponential`)
to the locked Wave 2 Track B contract `Conjectures.Goldbach.Ogp07.Common.MrtLocalU2Hyp`
with explicit saving exponent `c = 1 / 1400` and zero GRH / zero extra axioms.
-/

namespace Conjectures.Goldbach.Ogp07.MrtLocal

open Finset Real Complex
open scoped BigOperators Classical
open Conjectures.Goldbach.Ogp07.Common
open OAI.TwoPointCorrelations

noncomputable section

private lemma exp_exp_two_gt_ten : (10 : ℝ) < Real.exp (Real.exp 2) := by
  have he1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he2 : (4 : ℝ) < Real.exp 2 := by
    have h1 : (2 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
    have h2 : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have he4 : (16 : ℝ) < Real.exp 4 := by
    have h1 : (4 : ℝ) ^ 2 < (Real.exp 2) ^ 2 := by nlinarith
    have h2 : (Real.exp 2) ^ 2 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  exact lt_trans (by norm_num : (10 : ℝ) < 16) (lt_trans he4 (Real.exp_lt_exp.mpr he2))

private lemma log_le_two_mul_rpow_half {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hrp : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have h1 : Real.log (x ^ (1 / 2 : ℝ)) ≤ x ^ (1 / 2 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hrp
  rw [Real.log_rpow hxpos] at h1
  linarith

private lemma additiveCharacter_eq_eC (α : ℝ) (n : ℕ) :
    additiveCharacter α n = eC (α * (n : ℝ)) := by
  unfold additiveCharacter eC
  congr 1
  push_cast
  ring

private lemma shortExponentialSum_nat_eq (f : ℕ → ℂ) (H u : ℕ) (α : ℝ) :
    shortExponentialSum f H α (u : ℝ) =
      ∑ h ∈ Finset.Icc 1 H, f (u + h) * eC (α * ((u + h : ℕ) : ℝ)) := by
  unfold shortExponentialSum
  rw [Nat.floor_natCast u, show (u : ℝ) + (H : ℝ) = ((u + H : ℕ) : ℝ) by push_cast; ring,
    Nat.floor_natCast (u + H)]
  symm
  refine Finset.sum_nbij (fun h => u + h) ?_ ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_Icc] at hh ⊢
    omega
  · intro h₁ _ h₂ _ heq
    exact Nat.add_left_cancel heq
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_Icc] at hn
    refine ⟨n - u, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
  · intro h _
    rw [additiveCharacter_eq_eC]

private lemma sum_Icc_le_shortExponentialIntegral (f : ℕ → ℂ) {M H : ℕ} (hH1 : 1 ≤ H)
    (hHM : H ≤ M) (α : ℝ) :
    ∑ u ∈ Finset.Icc 0 (M - H), ‖∑ h ∈ Finset.Icc 1 H, f (u + h) * eC (α * ((u + h : ℕ) : ℝ))‖ ≤
      shortExponentialIntegral f M H α := by
  rw [shortExponentialIntegral_eq_sum]
  have hrew :
      (∑ u ∈ Finset.Icc 0 (M - H),
        ‖∑ h ∈ Finset.Icc 1 H, f (u + h) * eC (α * ((u + h : ℕ) : ℝ))‖) =
      ∑ u ∈ Finset.Icc 0 (M - H), ‖shortExponentialSum f H α (u : ℝ)‖ :=
    Finset.sum_congr rfl fun u _ => by rw [shortExponentialSum_nat_eq]
  rw [hrew]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
  intro u hu
  simp only [Finset.mem_Icc] at hu
  exact Finset.mem_range.mpr (by omega)

private lemma primesUpTo_eq_Icc_filter (M : ℕ) :
    primesUpTo M = (Finset.Icc 2 ⌊((2 * M : ℕ) : ℝ) / 2⌋₊).filter Nat.Prime := by
  have hfl : ⌊((2 * M : ℕ) : ℝ) / 2⌋₊ = M := by
    have hEq : ((2 * M : ℕ) : ℝ) / 2 = (M : ℝ) := by push_cast; ring
    rw [hEq, Nat.floor_natCast]
  rw [hfl]
  unfold primesUpTo
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hpM, hpp⟩
    exact ⟨⟨hpp.two_le, by omega⟩, hpp⟩
  · rintro ⟨⟨_, hpM⟩, hpp⟩
    exact ⟨by omega, hpp⟩

private lemma squaredDistance_eq_pretTerm {q : ℕ} (f : ℕ → ℂ) (χ : DirichletCharacter ℂ q)
    (t : ℝ) (M : ℕ) :
    squaredDistance f (characterTwist χ t) M =
      ∑ p ∈ (Finset.Icc 2 ⌊((2 * M : ℕ) : ℝ) / 2⌋₊).filter Nat.Prime,
        (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ) := by
  unfold squaredDistance
  rw [primesUpTo_eq_Icc_filter M]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold characterTwist
  have hconj :
      (starRingEnd ℂ) (χ (p : ZMod q) * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)) =
        star (χ (p : ZMod q)) * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ)) := by
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hstar : (starRingEnd ℂ) (χ (p : ZMod q)) = star (χ (p : ZMod q)) := rfl
    rw [hstar]
    congr 2
    push_cast
    ring
  rw [hconj, ← mul_assoc]

private lemma pretDist_bddBelow (X T : ℝ) {f : ℕ → ℂ} (hf : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) :
    BddBelow {r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log (2 * X ^ 2) ^ (1 / 125 : ℝ) ∧
      ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ T ∧
        r = ∑ p ∈ (Finset.Icc 2 ⌊X / 2⌋₊).filter Nat.Prime,
          (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)} := by
  refine ⟨0, ?_⟩
  rintro r ⟨q, _, _, χ, t, _, rfl⟩
  exact Finset.sum_nonneg fun p hp =>
    pretDist_term_nonneg χ (hf p (Finset.mem_filter.mp hp).2.pos) t

private lemma pretDist_le_mrtDistanceLowerBound {M H : ℕ} (hM2 : 2 ≤ M)
    {f : ℕ → ℂ} (hf : IsBoundedMult f) :
    MRTDistanceLowerBound f M H (pretDist ((2 * M : ℕ) : ℝ) (((2 * M : ℕ) : ℝ) ^ 2) f) := by
  intro q hq_pos hq_cut χ t ht
  rw [squaredDistance_eq_pretTerm f χ t M]
  unfold pretDist
  refine csInf_le (pretDist_bddBelow ((2 * M : ℕ) : ℝ) (((2 * M : ℕ) : ℝ) ^ 2) hf.1) ?_
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by linarith)
  have hM_le_8M2 : (M : ℝ) ≤ 2 * ((2 * M : ℕ) : ℝ) ^ 2 := by
    push_cast
    nlinarith
  have hq_le : (q : ℝ) ≤ Real.log (2 * ((2 * M : ℕ) : ℝ) ^ 2) ^ (1 / 125 : ℝ) := by
    have h1 : (q : ℝ) ≤ (Real.log (M : ℝ)) ^ (1 / (125 : ℝ)) :=
      hq_cut.trans (min_le_left _ _)
    have h2 : Real.log (M : ℝ) ≤ Real.log (2 * ((2 * M : ℕ) : ℝ) ^ 2) :=
      Real.log_le_log (by linarith) hM_le_8M2
    exact h1.trans (Real.rpow_le_rpow hlogM_nn h2 (by norm_num))
  have ht_le : |t| ≤ ((2 * M : ℕ) : ℝ) ^ 2 := by
    have hM_le_4M2 : (M : ℝ) ≤ ((2 * M : ℕ) : ℝ) ^ 2 := by
      push_cast
      nlinarith
    exact ht.trans hM_le_4M2
  exact ⟨q, hq_pos, hq_le, χ, t, ht_le, rfl⟩

/-- **Wave 2 Track B Deliverable (`MrtLocalU2Hyp`)** — fully unconditional (`c = 1 / 1400`),
proved from `Conjectures.Erdos.EpsMrtShortExponential` via `OAI.TwoPointCorrelations.mrtShortExponentialInput`. -/
theorem mrt_local_u2_proved : MrtLocalU2Hyp := by
  obtain ⟨C_mrt, hCmrt_pos, hMRT⟩ := mrtShortExponentialInput
  obtain ⟨C_mert, _, hMert⟩ := pretDist_le_two_log_log_add
  intro ε hε
  let c : ℝ := 1 / 1400
  have hc_pos : 0 < c := by positivity
  let C : ℝ := C_mrt * (1 + (1 + 2 * ε ^ (-(1 / 2 : ℝ))) * Real.exp (C_mert / 1400))
  have hC_pos : 0 < C := by positivity
  let M₀ : ℕ := max 80 ⌈Real.exp (Real.exp 2 / ε)⌉₊
  refine ⟨C, c, hC_pos, hc_pos, M₀, ?_⟩
  intro M hM H hH_ge hHM f hf _hf1 α
  have hM80 : 80 ≤ M := (le_max_left _ _).trans hM
  have hM2 : 2 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_exp : Real.exp (Real.exp 2 / ε) ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right 80 _).trans hM))
  have hlogM_ge : Real.exp 2 / ε ≤ Real.log (M : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hM_exp
  have hεlogM_ge : Real.exp 2 ≤ ε * Real.log (M : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlogM_ge hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at h
  have hMeps_ge : Real.exp (Real.exp 2) ≤ (M : ℝ) ^ ε := by
    rw [Real.rpow_def_of_pos hM_pos, mul_comm]
    exact Real.exp_le_exp.mpr hεlogM_ge
  have hH_ge_e2 : Real.exp (Real.exp 2) ≤ (H : ℝ) := hMeps_ge.trans hH_ge
  have hH10 : 10 ≤ H := by
    have : (10 : ℝ) < (H : ℝ) := lt_of_lt_of_le exp_exp_two_gt_ten hH_ge_e2
    exact_mod_cast this.le
  have hH1 : 1 ≤ H := by omega
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hlogH_ge_e2 : Real.exp 2 ≤ Real.log (H : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hH_ge_e2
  have he2_gt1 : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hlogH_ge1 : 1 ≤ Real.log (H : ℝ) := le_trans he2_gt1.le hlogH_ge_e2
  have hlogH_ge_εlogM : ε * Real.log (M : ℝ) ≤ Real.log (H : ℝ) := by
    have h1 : Real.log ((M : ℝ) ^ ε) ≤ Real.log (H : ℝ) :=
      Real.log_le_log (Real.rpow_pos_of_pos hM_pos ε) hH_ge
    rwa [Real.log_rpow hM_pos] at h1
  have hlogM_ge1 : 1 ≤ Real.log (M : ℝ) :=
    hlogH_ge1.trans (Real.log_le_log hH_pos (by exact_mod_cast hHM))
  have hlogM_pos : 0 < Real.log (M : ℝ) := lt_of_lt_of_le zero_lt_one hlogM_ge1
  set m_val : ℝ := pretDist ((2 * M : ℕ) : ℝ) (((2 * M : ℕ) : ℝ) ^ 2) f
  have h2M_ge160 : (160 : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by
    exact_mod_cast (show 160 ≤ 2 * M by omega)
  have hHalf : ((2 * M : ℕ) : ℝ) / 2 = (M : ℝ) := by push_cast; ring
  have hm_nn : 0 ≤ m_val := pretDist_nonneg (by linarith) (by positivity) hf.1
  have hm_le : m_val ≤ 2 * Real.log (Real.log (M : ℝ)) + C_mert := by
    have h1 := hMert ((2 * M : ℕ) : ℝ) (((2 * M : ℕ) : ℝ) ^ 2) f (by linarith) (by positivity) hf.1
    rwa [hHalf] at h1
  have hlow : MRTDistanceLowerBound f M H m_val := pretDist_le_mrtDistanceLowerBound hM2 hf
  have hmult : Multiplicative f := hf.2
  have hbdd : OneBounded f := hf.1
  have hstep := hMRT M H hH10 hHM f hmult hbdd m_val hlow α
  have hsum_le :
      ∑ u ∈ Finset.Icc 0 (M - H), ‖∑ h ∈ Finset.Icc 1 H, f (u + h) * eC (α * ((u + h : ℕ) : ℝ))‖ ≤
        C_mrt * (H : ℝ) * (M : ℝ) * (Real.exp (-m_val / 20) + mrtShortError M H) :=
    (sum_Icc_le_shortExponentialIntegral f hH1 hHM α).trans hstep
  have hexp_main : Real.exp (-m_val / 20) ≤ Real.exp (-c * m_val) := by
    refine Real.exp_le_exp.mpr ?_
    dsimp [c]
    linarith
  have hlogM_pow :
      (Real.log (M : ℝ)) ^ (-1 / (700 : ℝ)) ≤ Real.exp (C_mert / 1400) * Real.exp (-c * m_val) := by
    rw [Real.rpow_def_of_pos hlogM_pos, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    dsimp [c]
    linarith
  have hloglogH :
      Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ) ≤
        2 * ε ^ (-(1 / 2 : ℝ)) * (Real.log (M : ℝ)) ^ (-1 / (700 : ℝ)) := by
    have hlogH_pos : 0 < Real.log (H : ℝ) := lt_of_lt_of_le zero_lt_one hlogH_ge1
    have h1 : Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ) ≤
        2 * (Real.log (H : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      have hnum := log_le_two_mul_rpow_half hlogH_ge1
      have hdiv := div_le_div_of_nonneg_right hnum hlogH_pos.le
      refine hdiv.trans_eq ?_
      rw [mul_div_assoc, Real.rpow_neg hlogH_pos.le]
      have hsq : (Real.log (H : ℝ)) ^ (1 / 2 : ℝ) * (Real.log (H : ℝ)) ^ (1 / 2 : ℝ) = Real.log (H : ℝ) := by
        rw [← Real.rpow_add hlogH_pos]; norm_num
      have hne : (Real.log (H : ℝ)) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlogH_pos _).ne'
      field_simp [hne, hlogH_pos.ne']
      linarith
    have h2 : (Real.log (H : ℝ)) ^ (-(1 / 2 : ℝ)) ≤
        ε ^ (-(1 / 2 : ℝ)) * (Real.log (M : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      have hεM_pos : 0 < ε * Real.log (M : ℝ) := mul_pos hε hlogM_pos
      have hle := Real.rpow_le_rpow_of_nonpos hεM_pos hlogH_ge_εlogM (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      rw [Real.mul_rpow hε.le hlogM_pos.le] at hle
      exact hle
    have h3 : (Real.log (M : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ (Real.log (M : ℝ)) ^ (-1 / (700 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hlogM_ge1 (by norm_num)
    have h4 : ε ^ (-(1 / 2 : ℝ)) * (Real.log (M : ℝ)) ^ (-(1 / 2 : ℝ)) ≤
        ε ^ (-(1 / 2 : ℝ)) * (Real.log (M : ℝ)) ^ (-1 / (700 : ℝ)) :=
      mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hε.le _)
    calc
      Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ)
          ≤ 2 * (Real.log (H : ℝ)) ^ (-(1 / 2 : ℝ)) := h1
      _ ≤ 2 * (ε ^ (-(1 / 2 : ℝ)) * (Real.log (M : ℝ)) ^ (-1 / (700 : ℝ))) :=
          mul_le_mul_of_nonneg_left (h2.trans h4) (by norm_num)
      _ = 2 * ε ^ (-(1 / 2 : ℝ)) * (Real.log (M : ℝ)) ^ (-1 / (700 : ℝ)) := by ring
  have herr_le :
      Real.exp (-m_val / 20) + mrtShortError M H ≤
        (1 + (1 + 2 * ε ^ (-(1 / 2 : ℝ))) * Real.exp (C_mert / 1400)) * Real.exp (-c * m_val) := by
    unfold mrtShortError
    have hcoeff_nn : 0 ≤ 1 + 2 * ε ^ (-(1 / 2 : ℝ)) := by positivity
    have hsum_pow :
        Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ) + (Real.log (M : ℝ)) ^ (-1 / (700 : ℝ)) ≤
          (1 + 2 * ε ^ (-(1 / 2 : ℝ))) * (Real.log (M : ℝ)) ^ (-1 / (700 : ℝ)) := by
      linarith
    have hcomb := hsum_pow.trans (mul_le_mul_of_nonneg_left hlogM_pow hcoeff_nn)
    linarith [hexp_main, hcomb,
      show (1 + 2 * ε ^ (-(1 / 2 : ℝ))) * (Real.exp (C_mert / 1400) * Real.exp (-c * m_val)) =
        (1 + 2 * ε ^ (-(1 / 2 : ℝ))) * Real.exp (C_mert / 1400) * Real.exp (-c * m_val) by ring]
  have hfinal := hsum_le.trans (mul_le_mul_of_nonneg_left herr_le (by positivity))
  refine hfinal.trans_eq ?_
  dsimp [C]
  ring

end

end Conjectures.Goldbach.Ogp07.MrtLocal
