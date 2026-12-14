import Mathlib
import Conjectures.Goldbach.Ogp07CancellationBoth.L1Interface
import Conjectures.Goldbach.Ogp07CancellationBoth.MrtMinorArcC
import Conjectures.Goldbach.Ogp07CancellationBoth.MrtHalaszD
import Conjectures.Goldbach.Ogp07CancellationBoth.MrtMainAux

namespace Conjectures.Goldbach.Ogp07.Mrt

open Finset Real Complex Filter Topology
open scoped Classical BigOperators
open AnalyticNumberTheory.PrimeDistribution
open Conjectures.Goldbach.Ogp07.Common

noncomputable section

/-!
# MrtMain: Wave 1 Track B Unconditional Deliverables (MvMinorArcHyp, HalaszMeanValueHyp, MrtGlobalU2Hyp)

Exports the three Wave 1 Track B deliverables against L1Interface:
1. mv_minor_arc_proved : MvMinorArcHyp
2. halasz_mean_value_proved : HalaszMeanValueHyp
3. mrt_global_u2_proved : MrtGlobalU2Hyp
-/

/-- **Wave 1 Shared Deliverable 1 (`MvMinorArcHyp`)** — fully unconditional. -/
theorem mv_minor_arc_proved : MvMinorArcHyp := by
  obtain ⟨C, hC_pos, M₀, hMV⟩ := mv_minor_arc_bound
  refine ⟨C, 1 / 80, hC_pos, by norm_num, M₀, ?_⟩
  intro M hM f hf hf1 α a q R hR hRq hqM hcop happrox
  have hf_mv : IsMultBdd f := ⟨hf.1, hf.2⟩
  have hsum_eq : (∑ n ∈ Finset.Icc 1 M, f n * eC (α * (n : ℝ))) =
      ∑ n ∈ Finset.Icc 1 M, f n * AnalyticLargeSieve_aux.Ex (α * (n : ℝ)) :=
    Finset.sum_congr rfl fun n _ => by rw [eC_eq_Ex]
  rw [hsum_eq]
  exact hMV M hM f hf_mv hf1 α a q R hR hRq hqM hcop happrox

/-- **Wave 1 Shared Deliverable 2 (`HalaszMeanValueHyp`)** — fully unconditional (`c_H = 1/20`). -/
theorem halasz_mean_value_proved : HalaszMeanValueHyp := by
  obtain ⟨C, hC_pos, M₀, hHal⟩ := halasz_mean_value_bound
  refine ⟨C, hC_pos, M₀, ?_⟩
  intro M hM h T hh hh1 hT
  have hbd := hHal M hM h T hh.1 hh.2 hh1 hT
  simpa only [S_sum, archDistSq] using hbd


/-! ## Section 4: Major-Arc Character & Fixed-`u` Helpers -/

/-- Single-character Halász bound on `Icc 1 U` (`U ≥ M_hal`, `√M ≤ U ≤ M`) comparing `archDistSq`
to `pretDist (2 * M) (log (2 * M)) f`. -/
private lemma major_arc_char_bound
    {C_hal : ℝ} (hChal_pos : 0 < C_hal) {M_hal : ℕ}
    (hHal : ∀ M' : ℕ, M_hal ≤ M' → ∀ (h : ℕ → ℂ) (T : ℝ), IsBoundedMult h → h 1 = 1 → 1 ≤ T →
      ‖∑ n ∈ Finset.Icc 1 M', h n‖ ≤ (M' : ℝ) * C_hal *
        (Real.exp (-(1 / 20 : ℝ) * sInf {r : ℝ | ∃ t : ℝ, |t| ≤ T ∧ r = archDistSq M' h t}) +
          T ^ (-(1 / 4 : ℝ)) + (Real.log (M' : ℝ)) ^ (-(1 / 4 : ℝ))))
    {M U q r : ℕ} {f : ℕ → ℂ} (hf : IsBoundedMult f) (hf1 : f 1 = 1)
    (hlogM16 : (16 : ℝ) ≤ Real.log (M : ℝ))
    (hq1 : 1 ≤ q) (hr1 : 1 ≤ r) (hr_le_q : r ≤ q)
    (hU_ge_Mhal : M_hal ≤ U) (hU_ge2 : 2 ≤ U) (hU_le_M : U ≤ M)
    (hlogU_ge : Real.log (M : ℝ) / 2 ≤ Real.log (U : ℝ))
    {Q_star : ℝ} (hQs_eq : Q_star = Real.exp (pretDist ((2 * M : ℕ) : ℝ) (Real.log ((2 * M : ℕ) : ℝ)) f / 2000))
    (hQs_ge1 : 1 ≤ Q_star)
    (hq_lt_Qs : (q : ℝ) < Q_star)
    (hQs_le_pret : Q_star ≤ Real.log (2 * ((2 * M : ℕ) : ℝ) ^ 2) ^ (1 / 125 : ℝ))
    (hT_le_log2M : Q_star ^ 20 ≤ Real.log ((2 * M : ℕ) : ℝ))
    [NeZero r] (χ : DirichletCharacter ℂ r) :
    let m_val : ℝ := pretDist ((2 * M : ℕ) : ℝ) (Real.log ((2 * M : ℕ) : ℝ)) f
    let C_tail : ℝ := 2 * Real.log 2 + 8 * mertensOneBound
    ‖∑ m ∈ Finset.Icc 1 U, (if Nat.Coprime m q then f m else 0) * χ (m : ZMod r)‖ ≤
      (U : ℝ) * C_hal *
        (Real.exp (C_tail / 20) * Real.exp (-(1999 / 40000 : ℝ) * m_val) +
         Q_star ^ (-5 : ℝ) +
         2 * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ))) := by
  intro m_val C_tail
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hQs_pos : 0 < Q_star := lt_of_lt_of_le zero_lt_one hQs_ge1
  let T : ℝ := Q_star ^ 20
  have hT_ge1 : 1 ≤ T := one_le_pow₀ hQs_ge1
  let hχ : ℕ → ℂ := fun m => (if Nat.Coprime m q then f m else 0) * χ (m : ZMod r)
  have hhχ_bm : IsBoundedMult hχ := by
    constructor
    · intro n hn
      dsimp [hχ]; rw [norm_mul]
      have h1 : ‖if Nat.Coprime n q then f n else 0‖ ≤ 1 := by
        split_ifs
        · exact hf.1 n hn
        · simp
      exact (mul_le_mul h1 (norm_dirichletChar_le_one χ n) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
    · intro x y hx hy hxy
      dsimp [hχ]
      rw [Nat.cast_mul, map_mul]
      by_cases hxq : Nat.Coprime x q <;> by_cases hyq : Nat.Coprime y q
      · have hxyq : Nat.Coprime (x * y) q := hxq.mul_left hyq
        split_ifs
        rw [hf.2 x y hx hy hxy]; ring
      · have hnot : ¬ Nat.Coprime (x * y) q := fun h => hyq (Nat.coprime_mul_iff_left.mp h).2
        simp only [hnot, hyq, ite_false, zero_mul, mul_zero]
      · have hnot : ¬ Nat.Coprime (x * y) q := fun h => hxq (Nat.coprime_mul_iff_left.mp h).1
        simp only [hnot, hxq, ite_false, zero_mul]
      · have hnot : ¬ Nat.Coprime (x * y) q := fun h => hxq (Nat.coprime_mul_iff_left.mp h).1
        simp only [hnot, hxq, ite_false, zero_mul]
  have hhχ1 : hχ 1 = 1 := by
    simp [hχ, hf1]
  have hhal := hHal U hU_ge_Mhal hχ T hhχ_bm hhχ1 hT_ge1
  have hD_ge : (1999 / 2000 : ℝ) * m_val - C_tail ≤
      sInf {v : ℝ | ∃ t : ℝ, |t| ≤ T ∧ v = archDistSq U hχ t} := by
    refine le_csInf ⟨archDistSq U hχ 0, 0, by simp; linarith, rfl⟩ ?_
    rintro v ⟨t, htT, rfl⟩
    have hm_le_r : m_val ≤ ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
        (1 - (f p * χ (p : ZMod r) * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ) := by
      have hmem : (∑ p ∈ (Finset.Icc 2 ⌊((2 * M : ℕ) : ℝ) / 2⌋₊).filter Nat.Prime,
          (1 - (f p * star ((χ⁻¹ : DirichletCharacter ℂ r) p) *
            Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)) ∈
        {v : ℝ | ∃ q' : ℕ, 1 ≤ q' ∧ (q' : ℝ) ≤ Real.log (2 * ((2 * M : ℕ) : ℝ) ^ 2) ^ (1 / 125 : ℝ) ∧
          ∃ (ψ : DirichletCharacter ℂ q') (t' : ℝ), |t'| ≤ Real.log ((2 * M : ℕ) : ℝ) ∧
            v = ∑ p ∈ (Finset.Icc 2 ⌊((2 * M : ℕ) : ℝ) / 2⌋₊).filter Nat.Prime,
              (1 - (f p * star (ψ p) * Complex.exp (-Complex.I * (t' : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)} :=
        ⟨r, hr1, ((by exact_mod_cast hr_le_q : (r : ℝ) ≤ (q : ℝ)).trans hq_lt_Qs.le).trans hQs_le_pret,
          χ⁻¹, t, htT.trans hT_le_log2M, rfl⟩
      have hbdd : BddBelow {v : ℝ | ∃ q' : ℕ, 1 ≤ q' ∧ (q' : ℝ) ≤ Real.log (2 * ((2 * M : ℕ) : ℝ) ^ 2) ^ (1 / 125 : ℝ) ∧
          ∃ (ψ : DirichletCharacter ℂ q') (t' : ℝ), |t'| ≤ Real.log ((2 * M : ℕ) : ℝ) ∧
            v = ∑ p ∈ (Finset.Icc 2 ⌊((2 * M : ℕ) : ℝ) / 2⌋₊).filter Nat.Prime,
              (1 - (f p * star (ψ p) * Complex.exp (-Complex.I * (t' : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)} := by
        refine ⟨0, ?_⟩
        rintro _ ⟨_, _, _, ψ, t', _, rfl⟩
        exact Finset.sum_nonneg fun p hp => pretDist_term_nonneg ψ (hf.1 p (Finset.mem_filter.mp hp).2.pos) t'
      have hle : m_val ≤ ∑ p ∈ (Finset.Icc 2 ⌊((2 * M : ℕ) : ℝ) / 2⌋₊).filter Nat.Prime,
          (1 - (f p * star ((χ⁻¹ : DirichletCharacter ℂ r) p) *
            Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ) :=
        csInf_le hbdd hmem
      have hfl : ⌊((2 * M : ℕ) : ℝ) / 2⌋₊ = M := by
        rw [show ((2 * M : ℕ) : ℝ) / 2 = (M : ℝ) by push_cast; ring, Nat.floor_natCast]
      rw [hfl] at hle
      refine hle.trans_eq (Finset.sum_congr rfl fun p _ => ?_)
      rw [dirichletChar_star_inv χ (p : ZMod r)]
    have hsplit_P : (Finset.Icc 2 M).filter Nat.Prime =
        (Finset.Icc 2 U).filter Nat.Prime ∪ (Finset.Ioc U M).filter Nat.Prime := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩; by_cases hle : p ≤ U
        · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
    have hdisj_P : Disjoint ((Finset.Icc 2 U).filter Nat.Prime) ((Finset.Ioc U M).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
    rw [hsplit_P, Finset.sum_union hdisj_P] at hm_le_r
    have hdiff_U :
        (∑ p ∈ (Finset.Icc 2 U).filter Nat.Prime,
          (1 - (f p * χ (p : ZMod r) * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)) -
        archDistSq U hχ t ≤ m_val / 2000 := by
      unfold archDistSq
      rw [← Finset.sum_sub_distrib]
      have hle_ind : (∑ p ∈ (Finset.Icc 2 U).filter Nat.Prime,
          ((1 - (f p * χ (p : ZMod r) * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ) -
           (1 - (hχ p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ))) ≤
          ∑ p ∈ (Finset.Icc 2 U).filter Nat.Prime, if p ∈ q.primeFactors then (1 : ℝ) / (p : ℝ) else 0 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpp := (Finset.mem_filter.mp hp).2
        by_cases hcop_pq : Nat.Coprime p q
        · have hnot : p ∉ q.primeFactors := fun hmem =>
            hpp.not_dvd_one (hcop_pq.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hmem))
          dsimp only [hχ]
          split_ifs
          rw [sub_self]
        · have hpdvd : p ∣ q := by
            by_contra hnd; exact hcop_pq (hpp.coprime_iff_not_dvd.mpr hnd)
          have hmem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpdvd, by omega⟩
          simp only [hχ, hmem, hcop_pq, ite_true, ite_false, zero_mul, Complex.zero_re, sub_zero]
          have hnorm : ‖f p * χ (p : ZMod r) * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))‖ ≤ 1 := by
            rw [norm_mul, norm_mul, show -Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ) =
              ((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            exact (mul_le_mul (hf.1 p hpp.pos) (norm_dirichletChar_le_one χ p) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
          have hre : -1 ≤ (f p * χ (p : ZMod r) * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re := by
            linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hnorm)]
          rw [← sub_div]
          exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg p)
      refine hle_ind.trans ?_
      rw [← Finset.sum_filter]
      have hsub_q : ((Finset.Icc 2 U).filter Nat.Prime).filter (fun p => p ∈ q.primeFactors) ⊆ q.primeFactors :=
        fun p hp => (Finset.mem_filter.mp hp).2
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_q (fun _ _ _ => by positivity)).trans ?_
      refine (sum_inv_primeFactors_le_log hq1).trans ?_
      have hlog_q : Real.log (q : ℝ) ≤ Real.log Q_star := Real.log_le_log hq_pos hq_lt_Qs.le
      rw [hQs_eq, Real.log_exp] at hlog_q
      exact hlog_q
    have htail_UM : (∑ p ∈ (Finset.Ioc U M).filter Nat.Prime,
        (1 - (f p * χ (p : ZMod r) * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)) ≤
        C_tail := by
      have hle2 : (∑ p ∈ (Finset.Ioc U M).filter Nat.Prime,
          (1 - (f p * χ (p : ZMod r) * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)) ≤
          2 * ∑ p ∈ (Finset.Ioc U M).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have hpp := (Finset.mem_filter.mp hp).2
        have hnorm : ‖f p * χ (p : ZMod r) * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))‖ ≤ 1 := by
          rw [norm_mul, norm_mul, show -Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ) =
            ((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact (mul_le_mul (hf.1 p hpp.pos) (norm_dirichletChar_le_one χ p) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
        have hre : -1 ≤ (f p * χ (p : ZMod r) * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re := by
          linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hnorm)]
        rw [show 2 * ((1 : ℝ) / (p : ℝ)) = 2 / (p : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg p)
      refine hle2.trans ?_
      have hm := sum_inv_primes_Ioc_le hU_ge2 hU_le_M
      have hrat : Real.log (M : ℝ) / Real.log (U : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hlog_rat : Real.log (Real.log (M : ℝ) / Real.log (U : ℝ)) ≤ Real.log 2 :=
        Real.log_le_log (div_pos (by linarith) (by linarith)) hrat
      have herr : (4 * mertensOneBound) / Real.log (U : ℝ) ≤ 4 * mertensOneBound :=
        div_le_self (by linarith [mertensOneBound_pos]) (by linarith)
      dsimp [C_tail]; linarith
    linarith
  have hexp_D : Real.exp (-(1 / 20 : ℝ) * sInf {v : ℝ | ∃ t : ℝ, |t| ≤ T ∧ v = archDistSq U hχ t}) ≤
      Real.exp (C_tail / 20) * Real.exp (-(1999 / 40000 : ℝ) * m_val) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hT_rpow : T ^ (-(1 / 4 : ℝ)) = Q_star ^ (-5 : ℝ) := by
    dsimp [T]
    rw [← Real.rpow_natCast Q_star 20, ← Real.rpow_mul hQs_pos.le]; norm_num
  have hlogU_rpow : (Real.log (U : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ 2 * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) := by
    calc
      (Real.log (U : ℝ)) ^ (-(1 / 4 : ℝ))
        ≤ (Real.log (M : ℝ) / 2) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlogU_ge (by norm_num)
      _ = 2 ^ (1 / 4 : ℝ) * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) := by
          rw [Real.div_rpow (by linarith) (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
            neg_neg, mul_comm]
      _ ≤ 2 * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
  refine hhal.trans ?_
  rw [hT_rpow]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Uniform major-arc bound at fixed `u ∈ [M / Q_star^2, M]` via `q`-smooth factorization + character expansion. -/
private lemma major_arc_fixed_u_bound
    {C_hal : ℝ} (hChal_pos : 0 < C_hal) {M_hal : ℕ}
    (hHal : ∀ M' : ℕ, M_hal ≤ M' → ∀ (h : ℕ → ℂ) (T : ℝ), IsBoundedMult h → h 1 = 1 → 1 ≤ T →
      ‖∑ n ∈ Finset.Icc 1 M', h n‖ ≤ (M' : ℝ) * C_hal *
        (Real.exp (-(1 / 20 : ℝ) * sInf {r : ℝ | ∃ t : ℝ, |t| ≤ T ∧ r = archDistSq M' h t}) +
          T ^ (-(1 / 4 : ℝ)) + (Real.log (M' : ℝ)) ^ (-(1 / 4 : ℝ))))
    {M u q : ℕ} {a : ℤ} {f : ℕ → ℂ} (hf : IsBoundedMult f) (hf1 : f 1 = 1)
    (hM100 : 100 ≤ M) (hlogM16 : (16 : ℝ) ≤ Real.log (M : ℝ))
    (hq1 : 1 ≤ q)
    {Q_star : ℝ} (hQs_eq : Q_star = Real.exp (pretDist ((2 * M : ℕ) : ℝ) (Real.log ((2 * M : ℕ) : ℝ)) f / 2000))
    (hQs_ge1 : 1 ≤ Q_star)
    (hq_lt_Qs : (q : ℝ) < Q_star)
    (hQs_le_pret : Q_star ≤ Real.log (2 * ((2 * M : ℕ) : ℝ) ^ 2) ^ (1 / 125 : ℝ))
    (hQs7_le_M14 : Q_star ^ 7 ≤ (M : ℝ) ^ (1 / 4 : ℝ))
    (hM34_bd : 2 * (M : ℝ) ^ (1 / 2 : ℝ) + (M_hal : ℝ) + 10 ≤ (M : ℝ) ^ (3 / 4 : ℝ))
    (hT_le_log2M : Q_star ^ 20 ≤ Real.log ((2 * M : ℕ) : ℝ))
    (hu_lo : (M : ℝ) / Q_star ^ 2 ≤ (u : ℝ)) (hu_hi : u ≤ M) :
    let m_val : ℝ := pretDist ((2 * M : ℕ) : ℝ) (Real.log ((2 * M : ℕ) : ℝ)) f
    let C_tail : ℝ := 2 * Real.log 2 + 8 * mertensOneBound
    ‖∑ n ∈ Finset.Icc 1 u, f n * eC ((a : ℝ) * (n : ℝ) / (q : ℝ))‖ ≤
      (u : ℝ) * (4096 * Q_star ^ (-(9 / 4 : ℝ)) +
        4096 * Q_star ^ (5 / 4 : ℝ) * C_hal *
          (Real.exp (C_tail / 20) * Real.exp (-(1999 / 40000 : ℝ) * m_val) +
           Q_star ^ (-5 : ℝ) +
           2 * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)))) := by
  intro m_val C_tail
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hQs_pos : 0 < Q_star := lt_of_lt_of_le zero_lt_one hQs_ge1
  have hu_pos : (0 : ℝ) < (u : ℝ) := lt_of_lt_of_le (by positivity) hu_lo
  let g_rot : ℕ → ℂ := fun n => f n * eC ((a : ℝ) * (n : ℝ) / (q : ℝ))
  change ‖∑ n ∈ Finset.Icc 1 u, g_rot n‖ ≤ _
  rw [sum_Icc_eq_sum_smooth_coprime hq1 g_rot]
  let Smooth := (Finset.Icc 1 u).filter (fun d : ℕ => d.primeFactors ⊆ q.primeFactors)
  let Sm_lo := Smooth.filter (fun d : ℕ => (d : ℝ) ≤ Q_star ^ 5)
  let Sm_hi := Smooth.filter (fun d : ℕ => ¬ (d : ℝ) ≤ Q_star ^ 5)
  have hsp_d : (∑ d ∈ Smooth, ∑ m ∈ (Finset.Icc 1 (u / d)).filter (fun m => Nat.Coprime m q), g_rot (d * m)) =
      (∑ d ∈ Sm_lo, ∑ m ∈ (Finset.Icc 1 (u / d)).filter (fun m => Nat.Coprime m q), g_rot (d * m)) +
      (∑ d ∈ Sm_hi, ∑ m ∈ (Finset.Icc 1 (u / d)).filter (fun m => Nat.Coprime m q), g_rot (d * m)) :=
    (Finset.sum_filter_add_sum_filter_not Smooth (fun d : ℕ => (d : ℝ) ≤ Q_star ^ 5) _).symm
  rw [hsp_d]
  refine (norm_add_le _ _).trans ?_
  have htail_d : ‖∑ d ∈ Sm_hi, ∑ m ∈ (Finset.Icc 1 (u / d)).filter (fun m => Nat.Coprime m q), g_rot (d * m)‖ ≤
      (u : ℝ) * (4096 * Q_star ^ (-(9 / 4 : ℝ))) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ d ∈ Sm_hi,
        ‖∑ m ∈ (Finset.Icc 1 (u / d)).filter (fun m => Nat.Coprime m q), g_rot (d * m)‖ ≤
          (u : ℝ) * Q_star ^ (-(5 / 2 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
      intro d hd
      obtain ⟨hd_sm, hd_gt⟩ := Finset.mem_filter.mp hd
      push Not at hd_gt
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_sm).1).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have h1 : ‖∑ m ∈ (Finset.Icc 1 (u / d)).filter (fun m => Nat.Coprime m q), g_rot (d * m)‖ ≤
          ((u / d : ℕ) : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        calc
          (∑ m ∈ (Finset.Icc 1 (u / d)).filter (fun m => Nat.Coprime m q), ‖g_rot (d * m)‖)
            ≤ ∑ _m ∈ (Finset.Icc 1 (u / d)).filter (fun m => Nat.Coprime m q), (1 : ℝ) := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
              dsimp [g_rot]; rw [norm_mul, norm_eC, mul_one]; exact hf.1 _ (Nat.mul_pos hd1 hm1)
          _ ≤ ((Finset.Icc 1 (u / d)).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              exact_mod_cast Finset.card_filter_le _ _
          _ = ((u / d : ℕ) : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      refine h1.trans ((Nat.cast_div_le (m := u) (n := d) (α := ℝ)).trans ?_)
      have hd_split : (u : ℝ) / (d : ℝ) = (u : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add hd_pos, show (-(1 / 2 : ℝ)) + (-(1 / 2 : ℝ)) = -1 by norm_num,
          Real.rpow_neg_one, div_eq_mul_inv]
      have hd_rpow : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Q_star ^ (-(5 / 2 : ℝ)) := by
        have h := Real.rpow_le_rpow_of_nonpos (pow_pos hQs_pos 5) hd_gt.le (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)
        rwa [← Real.rpow_natCast Q_star 5, ← Real.rpow_mul hQs_pos.le,
          show ((5 : ℕ) : ℝ) * (-(1 / 2 : ℝ)) = -(5 / 2 : ℝ) by norm_num] at h
      rw [hd_split]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_rpow hu_pos.le) (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hsub_sm : Sm_hi ⊆ Smooth := Finset.filter_subset _ _
    have hsum_sm := (Finset.sum_le_sum_of_subset_of_nonneg hsub_sm (fun _ _ _ => by positivity)).trans
      (sum_rpow_neg_half_smooth_le hq1 u)
    have hq14 : (q : ℝ) ^ (1 / 4 : ℝ) ≤ Q_star ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hq_pos.le hq_lt_Qs.le (by norm_num)
    calc
      (u : ℝ) * Q_star ^ (-(5 / 2 : ℝ)) * ∑ d ∈ Sm_hi, (d : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ (u : ℝ) * Q_star ^ (-(5 / 2 : ℝ)) * (4096 * Q_star ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hsum_sm.trans (mul_le_mul_of_nonneg_left hq14 (by norm_num))) (by positivity)
      _ = (u : ℝ) * (4096 * (Q_star ^ (-(5 / 2 : ℝ)) * Q_star ^ (1 / 4 : ℝ))) := by ring
      _ = (u : ℝ) * (4096 * Q_star ^ (-(9 / 4 : ℝ))) := by
          rw [← Real.rpow_add hQs_pos]; norm_num
  have hmain_d : ‖∑ d ∈ Sm_lo, ∑ m ∈ (Finset.Icc 1 (u / d)).filter (fun m => Nat.Coprime m q), g_rot (d * m)‖ ≤
      (u : ℝ) * (4096 * Q_star ^ (5 / 4 : ℝ) * C_hal *
        (Real.exp (C_tail / 20) * Real.exp (-(1999 / 40000 : ℝ) * m_val) +
         Q_star ^ (-5 : ℝ) +
         2 * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)))) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm_d : ∀ d ∈ Sm_lo,
        ‖∑ m ∈ (Finset.Icc 1 (u / d)).filter (fun m => Nat.Coprime m q), g_rot (d * m)‖ ≤
          (d : ℝ) ^ (-(1 / 2 : ℝ)) * ((u : ℝ) * Q_star * C_hal *
            (Real.exp (C_tail / 20) * Real.exp (-(1999 / 40000 : ℝ) * m_val) +
             Q_star ^ (-5 : ℝ) +
             2 * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)))) := by
      intro d hd
      obtain ⟨hd_sm, hd_le5⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdI, hdpf⟩ := Finset.mem_filter.mp hd_sm
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hpull : (∑ m ∈ (Finset.Icc 1 (u / d)).filter (fun m => Nat.Coprime m q), g_rot (d * m)) =
          f d * ∑ m ∈ (Finset.Icc 1 (u / d)).filter (fun m => Nat.Coprime m q),
            f m * eC ((a : ℝ) * ((d * m : ℕ) : ℝ) / (q : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        obtain ⟨hmI, hm_cop_q⟩ := Finset.mem_filter.mp hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
        have hcop_dm : Nat.Coprime d m := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          let p := (Nat.gcd d m).minFac
          have hpp := Nat.minFac_prime hne
          have hpd := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left d m)
          have hpm := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right d m)
          have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors (hdpf (Nat.mem_primeFactors.mpr ⟨hpp, hpd, by omega⟩))
          exact hpp.not_dvd_one (hm_cop_q.gcd_eq_one ▸ Nat.dvd_gcd hpm hpq)
        dsimp [g_rot]
        rw [hf.2 d m hd1 hm1 hcop_dm, mul_assoc]
      rw [hpull, norm_mul]
      refine (mul_le_mul_of_nonneg_right (hf.1 d hd1) (norm_nonneg _)).trans ?_
      rw [one_mul]
      let g_d : ℕ := Nat.gcd d q
      let r : ℕ := q / g_d
      let d' : ℕ := d / g_d
      let a' : ℤ := a * (d' : ℤ)
      have hgd_pos : 0 < g_d := Nat.gcd_pos_of_pos_left q hd1
      have hgd_q : g_d * r = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right d q)
      have hgd_d : g_d * d' = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d q)
      have hr1 : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with h0 | hp
        · rw [h0, mul_zero] at hgd_q; omega
        · exact hp
      have hr_dvd_q : r ∣ q := ⟨g_d, by rw [mul_comm, hgd_q]⟩
      have hr_le_q : r ≤ q := Nat.div_le_self q g_d
      have hfrac_rew : ∀ m : ℕ, (a : ℝ) * ((d * m : ℕ) : ℝ) / (q : ℝ) = (a' : ℝ) * (m : ℝ) / (r : ℝ) := by
        intro m
        have ha'_R : (a' : ℝ) = (a : ℝ) * (d' : ℝ) := by dsimp [a']; push_cast; rfl
        have hgdR : (g_d : ℝ) ≠ 0 := by exact_mod_cast hgd_pos.ne'
        have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
        have h1 : (g_d : ℝ) * (d' : ℝ) = (d : ℝ) := by exact_mod_cast hgd_d
        have h2 : (g_d : ℝ) * (r : ℝ) = (q : ℝ) := by exact_mod_cast hgd_q
        rw [ha'_R, Nat.cast_mul, ← h1, ← h2]
        field_simp [hgdR, hrR]
      have hrew_eC : (∑ m ∈ (Finset.Icc 1 (u / d)).filter (fun m => Nat.Coprime m q),
            f m * eC ((a : ℝ) * ((d * m : ℕ) : ℝ) / (q : ℝ))) =
          ∑ m ∈ (Finset.Icc 1 (u / d)).filter (fun m => Nat.Coprime m q),
            f m * eC ((a' : ℝ) * (m : ℝ) / (r : ℝ)) :=
        Finset.sum_congr rfl fun m _ => by rw [hfrac_rew m]
      rw [hrew_eC]
      have : NeZero r := ⟨by omega⟩
      refine (norm_sum_coprime_eC_le_sum_chars hr1 hr_dvd_q a' f).trans ?_
      set U : ℕ := u / d
      have hU_ge_R : (M : ℝ) ^ (1 / 2 : ℝ) + (M_hal : ℝ) ≤ (U : ℝ) := by
        have hdiv_ge : (M : ℝ) / Q_star ^ 7 ≤ (u : ℝ) / (d : ℝ) := by
          calc
            (M : ℝ) / Q_star ^ 7 = ((M : ℝ) / Q_star ^ 2) / Q_star ^ 5 := by
              rw [div_div, ← pow_add]
            _ ≤ (u : ℝ) / (d : ℝ) := div_le_div₀ (by positivity) hu_lo hd_pos hd_le5
        have hM34_le : (M : ℝ) ^ (3 / 4 : ℝ) ≤ (M : ℝ) / Q_star ^ 7 := by
          rw [le_div_iff₀ (pow_pos hQs_pos 7)]
          calc
            (M : ℝ) ^ (3 / 4 : ℝ) * Q_star ^ 7
              ≤ (M : ℝ) ^ (3 / 4 : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_left hQs7_le_M14 (by positivity)
            _ = (M : ℝ) := by rw [← Real.rpow_add hM_pos, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
        have hfl : (u : ℝ) / (d : ℝ) - 1 < (U : ℝ) := by
          have h1 : U = ⌊(u : ℝ) / (d : ℝ)⌋₊ := (Nat.floor_div_eq_div (K := ℝ) u d).symm
          rw [h1]; linarith [Nat.lt_floor_add_one ((u : ℝ) / (d : ℝ))]
        linarith [hM34_bd, hM34_le, hdiv_ge, hfl, Real.rpow_nonneg hM_pos.le (1 / 2 : ℝ)]
      have hU_ge_Mhal : M_hal ≤ U := by
        have : (M_hal : ℝ) ≤ (U : ℝ) := by linarith [Real.rpow_nonneg hM_pos.le (1 / 2 : ℝ)]
        exact_mod_cast this
      have hU_ge_rtM : (M : ℝ) ^ (1 / 2 : ℝ) ≤ (U : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M_hal]
      have hU_le_M : U ≤ M := (Nat.div_le_self u d).trans hu_hi
      have hU_ge2 : 2 ≤ U := by
        have hrt : (2 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hM_pos.le]
          exact_mod_cast (by omega : 4 ≤ M)
        exact_mod_cast (hrt.trans hU_ge_rtM)
      have hlogU_ge : Real.log (M : ℝ) / 2 ≤ Real.log (U : ℝ) := by
        have h := Real.log_le_log (by positivity) hU_ge_rtM
        rwa [Real.log_rpow hM_pos, show (1 / 2 : ℝ) * Real.log (M : ℝ) = Real.log (M : ℝ) / 2 by ring] at h
      refine (Finset.sum_le_sum fun χ _ =>
        major_arc_char_bound hChal_pos hHal hf hf1 hlogM16 hq1 hr1 hr_le_q
          hU_ge_Mhal hU_ge2 hU_le_M hlogU_ge hQs_eq hQs_ge1 hq_lt_Qs hQs_le_pret hT_le_log2M χ).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard_r : (Fintype.card (DirichletCharacter ℂ r) : ℝ) ≤ Q_star := by
        have h1 : Fintype.card (DirichletCharacter ℂ r) = r.totient := by
          simpa only [Nat.card_eq_fintype_card] using
            DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r
        rw [h1]
        exact ((by exact_mod_cast (Nat.totient_le r).trans hr_le_q : (r.totient : ℝ) ≤ (q : ℝ)).trans hq_lt_Qs.le)
      have hU_le_ud : (U : ℝ) ≤ (u : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
        refine (Nat.cast_div_le (m := u) (n := d) (α := ℝ)).trans ?_
        have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        have h1 : (d : ℝ) ^ (-1 : ℝ) ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hd_ge1 (by norm_num)
        rw [Real.rpow_neg_one] at h1
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left h1 hu_pos.le
      calc
        (Fintype.card (DirichletCharacter ℂ r) : ℝ) * ((U : ℝ) * C_hal * _)
          ≤ Q_star * (((u : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ))) * C_hal * _) := by gcongr
        _ = (d : ℝ) ^ (-(1 / 2 : ℝ)) * ((u : ℝ) * Q_star * C_hal * _) := by ring
    refine (Finset.sum_le_sum hterm_d).trans ?_
    rw [← Finset.sum_mul]
    have hsub_sm : Sm_lo ⊆ Smooth := Finset.filter_subset _ _
    have hsum_sm := (Finset.sum_le_sum_of_subset_of_nonneg hsub_sm (fun _ _ _ => by positivity)).trans
      (sum_rpow_neg_half_smooth_le hq1 u)
    have hq14 : (q : ℝ) ^ (1 / 4 : ℝ) ≤ Q_star ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hq_pos.le hq_lt_Qs.le (by norm_num)
    set E_maj : ℝ :=
      Real.exp (C_tail / 20) * Real.exp (-(1999 / 40000 : ℝ) * m_val) +
        Q_star ^ (-5 : ℝ) +
        2 * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ))
    have hEmaj_nn : 0 ≤ E_maj := by dsimp [E_maj]; positivity
    calc
      (∑ d ∈ Sm_lo, (d : ℝ) ^ (-(1 / 2 : ℝ))) * ((u : ℝ) * Q_star * C_hal * E_maj)
        ≤ (4096 * Q_star ^ (1 / 4 : ℝ)) * ((u : ℝ) * Q_star * C_hal * E_maj) :=
          mul_le_mul_of_nonneg_right (hsum_sm.trans (mul_le_mul_of_nonneg_left hq14 (by norm_num))) (by positivity)
      _ = (u : ℝ) * (4096 * (Q_star ^ (1 / 4 : ℝ) * Q_star) * C_hal * E_maj) := by ring
      _ = (u : ℝ) * (4096 * Q_star ^ (5 / 4 : ℝ) * C_hal * E_maj) := by
          rw [show Q_star ^ (1 / 4 : ℝ) * Q_star = Q_star ^ (1 / 4 : ℝ) * Q_star ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hQs_pos, show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num]
  have hrhs_add : (u : ℝ) * (4096 * Q_star ^ (-(9 / 4 : ℝ)) +
      4096 * Q_star ^ (5 / 4 : ℝ) * C_hal *
        (Real.exp (C_tail / 20) * Real.exp (-(1999 / 40000 : ℝ) * m_val) +
         Q_star ^ (-5 : ℝ) +
         2 * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)))) =
      (u : ℝ) * (4096 * Q_star ^ (-(9 / 4 : ℝ))) +
      (u : ℝ) * (4096 * Q_star ^ (5 / 4 : ℝ) * C_hal *
        (Real.exp (C_tail / 20) * Real.exp (-(1999 / 40000 : ℝ) * m_val) +
         Q_star ^ (-5 : ℝ) +
         2 * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)))) := by ring
  linarith [htail_d, hmain_d, hrhs_add]

/-! ## Section 5: Main Wave 1 Theorem (`mrt_global_u2_proved : MrtGlobalU2Hyp`) -/

/-- Asymptotic threshold helper for `mrt_global_u2_proved` via `Filter.Tendsto`. -/
private lemma mrt_global_threshold (C_m : ℝ) (M_mv M_hal : ℕ) :
    ∃ M₀ : ℕ, max M_mv (max M_hal 100) ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
      (16 : ℝ) ≤ Real.log (M : ℝ) ∧
      Real.exp (C_m / 2000) * (Real.log (M : ℝ)) ^ (1 / 1000 : ℝ) ≤ (Real.log (M : ℝ)) ^ (1 / 125 : ℝ) ∧
      Real.exp (C_m / 100) * (Real.log (M : ℝ)) ^ (1 / 50 : ℝ) ≤ Real.log (M : ℝ) ∧
      Real.exp (9 * C_m / 8000) * (Real.log (M : ℝ)) ^ (9 / 4000 : ℝ) ≤ (Real.log (M : ℝ)) ^ (1 / 20 : ℝ) ∧
      (Real.log (M : ℝ)) ^ (7 / 125 : ℝ) ≤ (M : ℝ) ^ (1 / 4 : ℝ) ∧
      2 * (M : ℝ) ^ (1 / 2 : ℝ) + (M_hal : ℝ) + 10 ≤ (M : ℝ) ^ (3 / 4 : ℝ) := by
  have hlog_top : Tendsto (fun M : ℕ => Real.log (M : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ M : ℕ in atTop, (16 : ℝ) ≤ Real.log (M : ℝ) :=
    hlog_top.eventually (Filter.eventually_ge_atTop 16)
  have h2 : ∀ᶠ M : ℕ in atTop,
      Real.exp (C_m / 2000) * (Real.log (M : ℝ)) ^ (1 / 1000 : ℝ) ≤ (Real.log (M : ℝ)) ^ (1 / 125 : ℝ) := by
    have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 7 / 1000 by norm_num)).comp hlog_top
    filter_upwards [h1, ht.eventually (Filter.eventually_ge_atTop (Real.exp (C_m / 2000)))] with M hM16 hge
    have hpos : 0 < Real.log (M : ℝ) := by linarith
    calc
      Real.exp (C_m / 2000) * (Real.log (M : ℝ)) ^ (1 / 1000 : ℝ)
        ≤ (Real.log (M : ℝ)) ^ (7 / 1000 : ℝ) * (Real.log (M : ℝ)) ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right hge (by positivity)
      _ = (Real.log (M : ℝ)) ^ (1 / 125 : ℝ) := by rw [← Real.rpow_add hpos]; norm_num
  have h3 : ∀ᶠ M : ℕ in atTop,
      Real.exp (C_m / 100) * (Real.log (M : ℝ)) ^ (1 / 50 : ℝ) ≤ Real.log (M : ℝ) := by
    have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 49 / 50 by norm_num)).comp hlog_top
    filter_upwards [h1, ht.eventually (Filter.eventually_ge_atTop (Real.exp (C_m / 100)))] with M hM16 hge
    have hpos : 0 < Real.log (M : ℝ) := by linarith
    calc
      Real.exp (C_m / 100) * (Real.log (M : ℝ)) ^ (1 / 50 : ℝ)
        ≤ (Real.log (M : ℝ)) ^ (49 / 50 : ℝ) * (Real.log (M : ℝ)) ^ (1 / 50 : ℝ) :=
          mul_le_mul_of_nonneg_right hge (by positivity)
      _ = Real.log (M : ℝ) := by rw [← Real.rpow_add hpos, show (49 / 50 : ℝ) + 1 / 50 = 1 by norm_num, Real.rpow_one]
  have h4 : ∀ᶠ M : ℕ in atTop,
      Real.exp (9 * C_m / 8000) * (Real.log (M : ℝ)) ^ (9 / 4000 : ℝ) ≤ (Real.log (M : ℝ)) ^ (1 / 20 : ℝ) := by
    have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 191 / 4000 by norm_num)).comp hlog_top
    filter_upwards [h1, ht.eventually (Filter.eventually_ge_atTop (Real.exp (9 * C_m / 8000)))] with M hM16 hge
    have hpos : 0 < Real.log (M : ℝ) := by linarith
    calc
      Real.exp (9 * C_m / 8000) * (Real.log (M : ℝ)) ^ (9 / 4000 : ℝ)
        ≤ (Real.log (M : ℝ)) ^ (191 / 4000 : ℝ) * (Real.log (M : ℝ)) ^ (9 / 4000 : ℝ) :=
          mul_le_mul_of_nonneg_right hge (by positivity)
      _ = (Real.log (M : ℝ)) ^ (1 / 20 : ℝ) := by rw [← Real.rpow_add hpos]; norm_num
  have h5 : ∀ᶠ M : ℕ in atTop, (Real.log (M : ℝ)) ^ (7 / 125 : ℝ) ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by
    have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [h1, tendsto_natCast_atTop_atTop.eventually hlo] with M hM16 hle
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hlog_le : Real.log (M : ℝ) ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Real.log (M : ℝ) by linarith),
        abs_of_nonneg (Real.rpow_nonneg hM_nn _)] using hle
    have h1l : (Real.log (M : ℝ)) ^ (7 / 125 : ℝ) ≤ Real.log (M : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (7 / 125 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    exact h1l.trans hlog_le
  have h6 : ∀ᶠ M : ℕ in atTop, 2 * (M : ℝ) ^ (1 / 2 : ℝ) + (M_hal : ℝ) + 10 ≤ (M : ℝ) ^ (3 / 4 : ℝ) := by
    have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop (max M_hal 10),
      ht.eventually (Filter.eventually_ge_atTop ((M_hal : ℝ) + 12))] with M hMge hq
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    have hM12 : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
    have hmul : ((M_hal : ℝ) + 12) * (M : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) ^ (3 / 4 : ℝ) := by
      calc
        ((M_hal : ℝ) + 12) * (M : ℝ) ^ (1 / 2 : ℝ)
          ≤ (M : ℝ) ^ (1 / 4 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hq (by positivity)
        _ = (M : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
    nlinarith
  have hall := h1.and (h2.and (h3.and (h4.and (h5.and h6))))
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N₁, hN₁⟩ := hall
  exact ⟨max N₁ (max M_mv (max M_hal 100)), le_max_right _ _, fun M hM => hN₁ M ((le_max_left _ _).trans hM)⟩

/-- Major-arc case (`1 ≤ q < Q_star`) for `mrt_global_u2_proved`, via Abel summation + `major_arc_fixed_u_bound`. -/
private lemma mrt_global_major_arc_case
    {C_hal C_m c : ℝ} (hChal_pos : 0 < C_hal) (hc_le_2000 : c ≤ 1 / 2000) {M_hal : ℕ}
    (hHal : ∀ M' : ℕ, M_hal ≤ M' → ∀ (h : ℕ → ℂ) (T : ℝ), IsBoundedMult h → h 1 = 1 → 1 ≤ T →
      ‖∑ n ∈ Finset.Icc 1 M', h n‖ ≤ (M' : ℝ) * C_hal *
        (Real.exp (-(1 / 20 : ℝ) * sInf {r : ℝ | ∃ t : ℝ, |t| ≤ T ∧ r = archDistSq M' h t}) +
          T ^ (-(1 / 4 : ℝ)) + (Real.log (M' : ℝ)) ^ (-(1 / 4 : ℝ))))
    {M q Q : ℕ} {a : ℤ} {α : ℝ} {f : ℕ → ℂ} (hf : IsBoundedMult f) (hf1 : f 1 = 1)
    (hM100 : 100 ≤ M) (hlogM16 : (16 : ℝ) ≤ Real.log (M : ℝ))
    (hq1 : 1 ≤ q) (hQ_ge2 : 2 ≤ Q)
    (happrox_Q : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ)))
    {Q_star : ℝ} (hQs_eq : Q_star = Real.exp (pretDist ((2 * M : ℕ) : ℝ) (Real.log ((2 * M : ℕ) : ℝ)) f / 2000))
    (hQ_eq : Q = ⌊(M : ℝ) / Q_star⌋₊)
    (hQs_ge1 : 1 ≤ Q_star) (hminor : (q : ℝ) < Q_star)
    (hm_nn : 0 ≤ pretDist ((2 * M : ℕ) : ℝ) (Real.log ((2 * M : ℕ) : ℝ)) f)
    (hm_ub : pretDist ((2 * M : ℕ) : ℝ) (Real.log ((2 * M : ℕ) : ℝ)) f ≤ 2 * Real.log (Real.log (M : ℝ)) + C_m)
    (hQs_le_pret : Q_star ≤ Real.log (2 * ((2 * M : ℕ) : ℝ) ^ 2) ^ (1 / 125 : ℝ))
    (hQs7_le_M14 : Q_star ^ 7 ≤ (M : ℝ) ^ (1 / 4 : ℝ))
    (hM34_bd : 2 * (M : ℝ) ^ (1 / 2 : ℝ) + (M_hal : ℝ) + 10 ≤ (M : ℝ) ^ (3 / 4 : ℝ))
    (hT_log : Real.exp (C_m / 100) * (Real.log (M : ℝ)) ^ (1 / 50 : ℝ) ≤ Real.log (M : ℝ))
    (hQ94_rpow : Real.exp (9 * C_m / 8000) * (Real.log (M : ℝ)) ^ (9 / 4000 : ℝ) ≤ (Real.log (M : ℝ)) ^ (1 / 20 : ℝ)) :
    let m_val : ℝ := pretDist ((2 * M : ℕ) : ℝ) (Real.log ((2 * M : ℕ) : ℝ)) f
    let C_tail : ℝ := 2 * Real.log 2 + 8 * mertensOneBound
    let C_major : ℝ := 14 + 61440 + 61440 * C_hal * (Real.exp (C_tail / 20) + 1 + 2 * Real.exp (C_m / 10))
    ‖∑ n ∈ Finset.Icc 1 M, f n * eC (α * (n : ℝ))‖ ≤ (M : ℝ) * C_major * Real.exp (-c * m_val) := by
  intro m_val C_tail C_major
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hQs_pos : 0 < Q_star := lt_of_lt_of_le zero_lt_one hQs_ge1
  let β : ℝ := α - (a : ℝ) / (q : ℝ)
  have hβ_bd : |β| ≤ 2 * Q_star / ((q : ℝ) * (M : ℝ)) := by
    have hQ_ge_half : (M : ℝ) / (2 * Q_star) ≤ (Q : ℝ) := by
      have hlt : (M : ℝ) / Q_star < (Q : ℝ) + 1 := hQ_eq ▸ Nat.lt_floor_add_one _
      have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
      have : (M : ℝ) / (2 * Q_star) = ((M : ℝ) / Q_star) / 2 := by ring
      linarith
    refine happrox_Q.trans ?_
    calc
      1 / ((q : ℝ) * (Q : ℝ))
        ≤ 1 / ((q : ℝ) * ((M : ℝ) / (2 * Q_star))) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hQ_ge_half hq_pos.le)
      _ = 2 * Q_star / ((q : ℝ) * (M : ℝ)) := by field_simp [hq_pos.ne', hM_pos.ne', hQs_pos.ne']
  have hβ_le_M : |β| ≤ 2 * Q_star / (M : ℝ) := by
    refine hβ_bd.trans ?_
    exact div_le_div_of_nonneg_left (by positivity) hM_pos
      (by nlinarith [show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq1])
  let g_rot : ℕ → ℂ := fun n => f n * eC ((a : ℝ) * (n : ℝ) / (q : ℝ))
  have hrew_rot : (∑ n ∈ Finset.Icc 1 M, f n * eC (α * (n : ℝ))) =
      ∑ n ∈ Finset.Icc 1 M, g_rot n * eC (β * (n : ℝ)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [g_rot, β]
    rw [mul_assoc, ← eC_add,
      show (a : ℝ) * (n : ℝ) / (q : ℝ) + (α - (a : ℝ) / (q : ℝ)) * (n : ℝ) = α * (n : ℝ) by ring]
  rw [hrew_rot]
  have habel := norm_sum_mul_eC_le_abel g_rot β (by omega : 1 ≤ M)
  let B_u : ℝ :=
    4096 * Q_star ^ (-(9 / 4 : ℝ)) +
    4096 * Q_star ^ (5 / 4 : ℝ) * C_hal *
      (Real.exp (C_tail / 20) * Real.exp (-(1999 / 40000 : ℝ) * m_val) +
       Q_star ^ (-5 : ℝ) +
       2 * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)))
  have hBu_nn : 0 ≤ B_u := by positivity
  have hT_le_log2M : Q_star ^ 20 ≤ Real.log ((2 * M : ℕ) : ℝ) := by
    have hT_le_logM : Q_star ^ 20 ≤ Real.log (M : ℝ) := by
      have h1 : Q_star ^ 20 ≤ Real.exp (C_m / 100) * (Real.log (M : ℝ)) ^ (1 / 50 : ℝ) := by
        rw [hQs_eq, ← Real.exp_nat_mul]
        have harg : (20 : ℕ) * (m_val / 2000) ≤ C_m / 100 + (1 / 50 : ℝ) * Real.log (Real.log (M : ℝ)) := by
          push_cast; linarith
        calc
          Real.exp ((20 : ℕ) * (m_val / 2000))
            ≤ Real.exp (C_m / 100 + (1 / 50 : ℝ) * Real.log (Real.log (M : ℝ))) := Real.exp_le_exp.mpr harg
          _ = Real.exp (C_m / 100) * Real.exp ((1 / 50 : ℝ) * Real.log (Real.log (M : ℝ))) := Real.exp_add _ _
          _ = Real.exp (C_m / 100) * (Real.log (M : ℝ)) ^ (1 / 50 : ℝ) := by
              rw [Real.rpow_def_of_pos (by linarith), mul_comm (Real.log (Real.log (M : ℝ)))]
      exact h1.trans hT_log
    exact hT_le_logM.trans (Real.log_le_log hM_pos (by exact_mod_cast (by omega : M ≤ 2 * M)))
  have hmaj_u : ∀ u : ℕ, (M : ℝ) / (Q_star ^ 2) ≤ (u : ℝ) → u ≤ M →
      ‖∑ n ∈ Finset.Icc 1 u, g_rot n‖ ≤ (u : ℝ) * B_u := fun u hu_lo hu_hi =>
    major_arc_fixed_u_bound hChal_pos hHal hf hf1 hM100 hlogM16 hq1 hQs_eq hQs_ge1
      hminor hQs_le_pret hQs7_le_M14 hM34_bd hT_le_log2M hu_lo hu_hi
  have hM_ge_cut : (M : ℝ) / Q_star ^ 2 ≤ (M : ℝ) :=
    div_le_self hM_pos.le (one_le_pow₀ hQs_ge1)
  have hFM := hmaj_u M hM_ge_cut le_rfl
  have hsum_u : (∑ u ∈ Finset.Icc 1 (M - 1), ‖∑ n ∈ Finset.Icc 1 u, g_rot n‖) ≤
      (M : ℝ) * ((M : ℝ) / Q_star ^ 2) + (M : ℝ) * ((M : ℝ) * B_u) := by
    let U_lo := (Finset.Icc 1 (M - 1)).filter (fun u : ℕ => (u : ℝ) < (M : ℝ) / Q_star ^ 2)
    let U_hi := (Finset.Icc 1 (M - 1)).filter (fun u : ℕ => ¬ (u : ℝ) < (M : ℝ) / Q_star ^ 2)
    rw [(Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (M - 1)) (fun u : ℕ => (u : ℝ) < (M : ℝ) / Q_star ^ 2) _).symm]
    have hlo : (∑ u ∈ U_lo, ‖∑ n ∈ Finset.Icc 1 u, g_rot n‖) ≤ (M : ℝ) * ((M : ℝ) / Q_star ^ 2) := by
      have hterm : ∀ u ∈ U_lo, ‖∑ n ∈ Finset.Icc 1 u, g_rot n‖ ≤ (M : ℝ) / Q_star ^ 2 := by
        intro u hu
        have h1 : ‖∑ n ∈ Finset.Icc 1 u, g_rot n‖ ≤ (u : ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          calc
            (∑ n ∈ Finset.Icc 1 u, ‖g_rot n‖) ≤ ∑ _n ∈ Finset.Icc 1 u, (1 : ℝ) := by
              refine Finset.sum_le_sum fun n hn => ?_
              dsimp [g_rot]; rw [norm_mul, norm_eC, mul_one]
              exact hf.1 n (Finset.mem_Icc.mp hn).1
            _ = (u : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
        exact h1.trans (Finset.mem_filter.mp hu).2.le
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (U_lo.card : ℝ) ≤ (M : ℝ) := by
        have : U_lo.card ≤ (Finset.Icc 1 (M - 1)).card := Finset.card_filter_le _ _
        rw [Nat.card_Icc, Nat.add_sub_cancel] at this
        exact_mod_cast (this.trans (Nat.sub_le M 1))
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    have hhi : (∑ u ∈ U_hi, ‖∑ n ∈ Finset.Icc 1 u, g_rot n‖) ≤ (M : ℝ) * ((M : ℝ) * B_u) := by
      have hterm : ∀ u ∈ U_hi, ‖∑ n ∈ Finset.Icc 1 u, g_rot n‖ ≤ (M : ℝ) * B_u := by
        intro u hu
        obtain ⟨huI, huge⟩ := Finset.mem_filter.mp hu
        push Not at huge
        have huM : u ≤ M := (Finset.mem_Icc.mp huI).2.trans (Nat.sub_le M 1)
        exact (hmaj_u u huge huM).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast huM) hBu_nn)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (U_hi.card : ℝ) ≤ (M : ℝ) := by
        have : U_hi.card ≤ (Finset.Icc 1 (M - 1)).card := Finset.card_filter_le _ _
        rw [Nat.card_Icc, Nat.add_sub_cancel] at this
        exact_mod_cast (this.trans (Nat.sub_le M 1))
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    linarith
  have habel_comb : ‖∑ n ∈ Finset.Icc 1 M, g_rot n * eC (β * (n : ℝ))‖ ≤
      (M : ℝ) * (14 / Q_star + 15 * Q_star * B_u) := by
    have h1 : 7 * |β| * ((M : ℝ) * ((M : ℝ) / Q_star ^ 2) + (M : ℝ) * ((M : ℝ) * B_u)) ≤
        (M : ℝ) * (14 / Q_star + 14 * Q_star * B_u) := by
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_le_M (by norm_num : (0 : ℝ) ≤ 7))
        (show 0 ≤ (M : ℝ) * ((M : ℝ) / Q_star ^ 2) + (M : ℝ) * ((M : ℝ) * B_u) by positivity)
      refine h2.trans_eq ?_
      field_simp [hM_pos.ne', hQs_pos.ne']; norm_num
    have h2 : (M : ℝ) * B_u ≤ (M : ℝ) * (Q_star * B_u) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hBu_nn hQs_ge1) hM_pos.le
    have h3 : 7 * |β| * ∑ u ∈ Finset.Icc 1 (M - 1), ‖∑ n ∈ Finset.Icc 1 u, g_rot n‖ ≤
        7 * |β| * ((M : ℝ) * ((M : ℝ) / Q_star ^ 2) + (M : ℝ) * ((M : ℝ) * B_u)) :=
      mul_le_mul_of_nonneg_left hsum_u (by positivity)
    linarith [habel, hFM, h1, h2, h3]
  have hcm_le : c * m_val ≤ m_val / 2000 :=
    (mul_le_mul_of_nonneg_right hc_le_2000 hm_nn).trans_eq (by ring)
  have hA1 : 14 / Q_star ≤ 14 * Real.exp (-c * m_val) := by
    rw [hQs_eq, div_eq_mul_inv, ← Real.exp_neg]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hcm_le])) (by norm_num)
  have hA2 : 15 * Q_star * (4096 * Q_star ^ (-(9 / 4 : ℝ))) ≤ 61440 * Real.exp (-c * m_val) := by
    have heq : 15 * Q_star * (4096 * Q_star ^ (-(9 / 4 : ℝ))) = 61440 * Q_star ^ (-(5 / 4 : ℝ)) := by
      rw [show 15 * Q_star * (4096 * Q_star ^ (-(9 / 4 : ℝ))) =
        61440 * (Q_star ^ (1 : ℝ) * Q_star ^ (-(9 / 4 : ℝ))) by rw [Real.rpow_one]; ring,
        ← Real.rpow_add hQs_pos]; norm_num
    rw [heq, hQs_eq, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hcm_le, hm_nn])) (by norm_num)
  have hA3_pref : 15 * Q_star * (4096 * Q_star ^ (5 / 4 : ℝ) * C_hal) =
      61440 * C_hal * Q_star ^ (9 / 4 : ℝ) := by
    rw [show 15 * Q_star * (4096 * Q_star ^ (5 / 4 : ℝ) * C_hal) =
      61440 * C_hal * (Q_star ^ (1 : ℝ) * Q_star ^ (5 / 4 : ℝ)) by rw [Real.rpow_one]; ring,
      ← Real.rpow_add hQs_pos]; norm_num
  have hA3a : Q_star ^ (9 / 4 : ℝ) * (Real.exp (C_tail / 20) * Real.exp (-(1999 / 40000 : ℝ) * m_val)) ≤
      Real.exp (C_tail / 20) * Real.exp (-c * m_val) := by
    rw [hQs_eq, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
      show Real.exp (m_val / 2000 * (9 / 4)) * (Real.exp (C_tail / 20) * Real.exp (-(1999 / 40000 : ℝ) * m_val)) =
        Real.exp (C_tail / 20) * (Real.exp (m_val / 2000 * (9 / 4)) * Real.exp (-(1999 / 40000 : ℝ) * m_val)) by ring,
      ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hcm_le, hm_nn])) (Real.exp_pos _).le
  have hA3b : Q_star ^ (9 / 4 : ℝ) * Q_star ^ (-5 : ℝ) ≤ Real.exp (-c * m_val) := by
    rw [← Real.rpow_add hQs_pos, hQs_eq, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    exact Real.exp_le_exp.mpr (by linarith [hcm_le, hm_nn])
  have hA3c : Q_star ^ (9 / 4 : ℝ) * (2 * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ))) ≤
      2 * Real.exp (C_m / 10) * Real.exp (-c * m_val) := by
    have hQ94_le : Q_star ^ (9 / 4 : ℝ) ≤ (Real.log (M : ℝ)) ^ (1 / 20 : ℝ) := by
      have h1 : Q_star ^ (9 / 4 : ℝ) ≤ Real.exp (9 * C_m / 8000) * (Real.log (M : ℝ)) ^ (9 / 4000 : ℝ) := by
        rw [hQs_eq, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        have harg : m_val / 2000 * (9 / 4 : ℝ) ≤ 9 * C_m / 8000 + (9 / 4000 : ℝ) * Real.log (Real.log (M : ℝ)) := by linarith
        calc
          Real.exp (m_val / 2000 * (9 / 4 : ℝ))
            ≤ Real.exp (9 * C_m / 8000 + (9 / 4000 : ℝ) * Real.log (Real.log (M : ℝ))) := Real.exp_le_exp.mpr harg
          _ = Real.exp (9 * C_m / 8000) * Real.exp ((9 / 4000 : ℝ) * Real.log (Real.log (M : ℝ))) := Real.exp_add _ _
          _ = Real.exp (9 * C_m / 8000) * (Real.log (M : ℝ)) ^ (9 / 4000 : ℝ) := by
              rw [Real.rpow_def_of_pos (by linarith), mul_comm (Real.log (Real.log (M : ℝ)))]
      exact h1.trans hQ94_rpow
    have hlog_dec : (Real.log (M : ℝ)) ^ (-(1 / 5 : ℝ)) ≤ Real.exp (C_m / 10) * Real.exp (-c * m_val) := by
      rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hcm_le, hm_ub, hm_nn])
    calc
      Q_star ^ (9 / 4 : ℝ) * (2 * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)))
        ≤ (Real.log (M : ℝ)) ^ (1 / 20 : ℝ) * (2 * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_right hQ94_le (by positivity)
      _ = 2 * ((Real.log (M : ℝ)) ^ (1 / 20 : ℝ) * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ))) := by ring
      _ = 2 * (Real.log (M : ℝ)) ^ (-(1 / 5 : ℝ)) := by rw [← Real.rpow_add (by linarith)]; norm_num
      _ ≤ 2 * (Real.exp (C_m / 10) * Real.exp (-c * m_val)) := mul_le_mul_of_nonneg_left hlog_dec (by norm_num)
      _ = 2 * Real.exp (C_m / 10) * Real.exp (-c * m_val) := by ring
  have htotal_maj : 14 / Q_star + 15 * Q_star * B_u ≤ C_major * Real.exp (-c * m_val) := by
    have hexpand_Bu : 15 * Q_star * B_u =
        15 * Q_star * (4096 * Q_star ^ (-(9 / 4 : ℝ))) +
        61440 * C_hal * (Q_star ^ (9 / 4 : ℝ) * (Real.exp (C_tail / 20) * Real.exp (-(1999 / 40000 : ℝ) * m_val)) +
          Q_star ^ (9 / 4 : ℝ) * Q_star ^ (-5 : ℝ) +
          Q_star ^ (9 / 4 : ℝ) * (2 * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)))) := by
      dsimp [B_u]
      rw [mul_add]
      congr 1
      rw [← mul_assoc (15 * Q_star), hA3_pref]; ring
    rw [hexpand_Bu]
    have h3sum : 61440 * C_hal * (Q_star ^ (9 / 4 : ℝ) * (Real.exp (C_tail / 20) * Real.exp (-(1999 / 40000 : ℝ) * m_val)) +
          Q_star ^ (9 / 4 : ℝ) * Q_star ^ (-5 : ℝ) +
          Q_star ^ (9 / 4 : ℝ) * (2 * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)))) ≤
        61440 * C_hal * (Real.exp (C_tail / 20) + 1 + 2 * Real.exp (C_m / 10)) * Real.exp (-c * m_val) := by
      have hsum := add_le_add (add_le_add hA3a hA3b) hA3c
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 61440 * C_hal)
      exact hmul.trans_eq (by ring)
    dsimp [C_major]
    linarith [hA1, hA2, h3sum]
  refine habel_comb.trans ?_
  calc
    (M : ℝ) * (14 / Q_star + 15 * Q_star * B_u)
      ≤ (M : ℝ) * (C_major * Real.exp (-c * m_val)) := mul_le_mul_of_nonneg_left htotal_maj hM_pos.le
    _ = (M : ℝ) * C_major * Real.exp (-c * m_val) := by ring

/-- **Wave 1 Deliverable 3 (`MrtGlobalU2Hyp`)** — fully unconditional Halász + Montgomery–Vaughan
global exponential sum bound for all 1-bounded multiplicative `f` (`f 1 = 1`). -/
theorem mrt_global_u2_proved : MrtGlobalU2Hyp := by
  obtain ⟨C_mv, c_mv, hCmv_pos, hcmv_pos, M_mv, hMV⟩ := mv_minor_arc_proved
  obtain ⟨C_hal, hChal_pos, M_hal, hHal⟩ := halasz_mean_value_proved
  obtain ⟨C_m, hCm_pos, hMert_m⟩ := pretDist_le_two_log_log_add
  obtain ⟨M₀, hM₀_ge, hM₀_all⟩ := mrt_global_threshold C_m M_mv M_hal
  let C_tail : ℝ := 2 * Real.log 2 + 8 * mertensOneBound
  let c : ℝ := min (c_mv / 2000) (1 / 2000)
  have hc_pos : 0 < c := lt_min (by positivity) (by norm_num)
  let C_minor : ℝ := C_mv * (1 + Real.exp (c_mv * C_m / 2))
  let C_major : ℝ := 14 + 61440 + 61440 * C_hal * (Real.exp (C_tail / 20) + 1 + 2 * Real.exp (C_m / 10))
  let C : ℝ := max C_minor C_major
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : 0 < C_minor) (le_max_left _ _)
  refine ⟨C, c, hC_pos, hc_pos, M₀, ?_⟩
  intro M hM f hf hf1 α
  obtain ⟨hlogM16, hQ_rpow, hT_log, hQ94_rpow, hQ7_M14, hM34_bd⟩ := hM₀_all M hM
  have hM_mv : M_mv ≤ M := ((le_max_left _ _).trans hM₀_ge).trans hM
  have hM100 : 100 ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans (hM₀_ge.trans hM)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h2M_ge6 : (6 : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ 2 * M)
  have hlog2M_pos : 0 < Real.log ((2 * M : ℕ) : ℝ) := by
    have : (M : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ 2 * M)
    linarith [Real.log_le_log hM_pos this]
  let m_val : ℝ := pretDist ((2 * M : ℕ) : ℝ) (Real.log ((2 * M : ℕ) : ℝ)) f
  have hm_nn : 0 ≤ m_val := pretDist_nonneg (by linarith) hlog2M_pos.le hf.1
  have hm_ub : m_val ≤ 2 * Real.log (Real.log (M : ℝ)) + C_m := by
    have h := hMert_m ((2 * M : ℕ) : ℝ) (Real.log ((2 * M : ℕ) : ℝ)) f h2M_ge6 hlog2M_pos.le hf.1
    have hhalf : ((2 * M : ℕ) : ℝ) / 2 = (M : ℝ) := by push_cast; ring
    rwa [hhalf] at h
  let Q_star : ℝ := Real.exp (m_val / 2000)
  have hQs_ge1 : 1 ≤ Q_star := Real.one_le_exp (by linarith)
  have hQs_pos : 0 < Q_star := lt_of_lt_of_le zero_lt_one hQs_ge1
  have hQs_le_log : Q_star ≤ (Real.log (M : ℝ)) ^ (1 / 125 : ℝ) := by
    have h1 : Q_star ≤ Real.exp (C_m / 2000) * (Real.log (M : ℝ)) ^ (1 / 1000 : ℝ) := by
      dsimp [Q_star]
      have harg : m_val / 2000 ≤ C_m / 2000 + (1 / 1000 : ℝ) * Real.log (Real.log (M : ℝ)) := by linarith
      calc
        Real.exp (m_val / 2000)
          ≤ Real.exp (C_m / 2000 + (1 / 1000 : ℝ) * Real.log (Real.log (M : ℝ))) := Real.exp_le_exp.mpr harg
        _ = Real.exp (C_m / 2000) * Real.exp ((1 / 1000 : ℝ) * Real.log (Real.log (M : ℝ))) := Real.exp_add _ _
        _ = Real.exp (C_m / 2000) * (Real.log (M : ℝ)) ^ (1 / 1000 : ℝ) := by
            rw [Real.rpow_def_of_pos (by linarith), mul_comm (Real.log (Real.log (M : ℝ)))]
    exact h1.trans hQ_rpow
  have hQs_le_pret : Q_star ≤ Real.log (2 * ((2 * M : ℕ) : ℝ) ^ 2) ^ (1 / 125 : ℝ) := by
    refine hQs_le_log.trans (Real.rpow_le_rpow (by linarith) ?_ (by norm_num))
    refine Real.log_le_log hM_pos ?_
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    push_cast; nlinarith
  have hQs7_le_M14 : Q_star ^ 7 ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : Q_star ^ 7 ≤ ((Real.log (M : ℝ)) ^ (1 / 125 : ℝ)) ^ (7 : ℕ) :=
      pow_le_pow_left₀ hQs_pos.le hQs_le_log 7
    rw [← Real.rpow_natCast ((Real.log (M : ℝ)) ^ _), ← Real.rpow_mul (by linarith)] at h1
    have h2 : (1 / 125 : ℝ) * ((7 : ℕ) : ℝ) = 7 / 125 := by norm_num
    rw [h2] at h1
    exact h1.trans hQ7_M14
  have hM_div_Qs_ge2 : (2 : ℝ) ≤ (M : ℝ) / Q_star := by
    rw [le_div_iff₀ hQs_pos]
    have hQs_le_M14 : Q_star ≤ (M : ℝ) ^ (1 / 4 : ℝ) :=
      (le_self_pow₀ hQs_ge1 (by norm_num : 7 ≠ 0)).trans hQs7_le_M14
    have hM14_le : (M : ℝ) ^ (1 / 4 : ℝ) ≤ (M : ℝ) / 2 := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
      have h1 : (M : ℝ) ^ (1 / 4 : ℝ) * 2 ≤ (M : ℝ) ^ (3 / 4 : ℝ) := by
        have h14 : (M : ℝ) ^ (1 / 4 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
        have hMhal_nn : (0 : ℝ) ≤ (M_hal : ℝ) := Nat.cast_nonneg M_hal
        linarith
      have h34_le : (M : ℝ) ^ (3 / 4 : ℝ) ≤ (M : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq
          (Real.rpow_one _)
      linarith
    linarith
  -- Dirichlet approximation at Q = ⌊M / Q_star⌋₊
  let Q : ℕ := ⌊(M : ℝ) / Q_star⌋₊
  have hQ_ge2 : 2 ≤ Q := Nat.le_floor hM_div_Qs_ge2
  obtain ⟨a, q, hq1, hqQ, hcop, happrox_Q⟩ := dirichlet_approx α (by omega : 1 ≤ Q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq_le_MQ : (q : ℝ) ≤ (M : ℝ) / Q_star :=
    (by exact_mod_cast hqQ : (q : ℝ) ≤ (Q : ℝ)).trans (Nat.floor_le (by positivity))
  -- Split into Minor Arc (Q_star ≤ q) vs Major Arc (q < Q_star)
  by_cases hminor : Q_star ≤ (q : ℝ)
  · -- CASE 1: MINOR ARC (Q_star ≤ q ≤ M / Q_star)
    have happrox_sq : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) := by
      refine happrox_Q.trans ?_
      rw [sq]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hqQ) hq_pos.le)
    have hmv := hMV M hM_mv f hf hf1 α a q Q_star hQs_ge1 hminor hq_le_MQ hcop happrox_sq
    have hterm1 : Q_star ^ (-c_mv) ≤ Real.exp (-c * m_val) := by
      dsimp [Q_star]
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      refine Real.exp_le_exp.mpr ?_
      have hc_le : c ≤ c_mv / 2000 := min_le_left _ _
      nlinarith
    have hterm2 : (Real.log (M : ℝ)) ^ (-c_mv) ≤ Real.exp (c_mv * C_m / 2) * Real.exp (-c * m_val) := by
      rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hlog_ge : (m_val - C_m) / 2 ≤ Real.log (Real.log (M : ℝ)) := by linarith
      have hc_le : c ≤ c_mv / 2 := (min_le_left _ _).trans (by linarith)
      nlinarith
    refine hmv.trans ?_
    calc
      (M : ℝ) * C_mv * (Q_star ^ (-c_mv) + (Real.log (M : ℝ)) ^ (-c_mv))
        ≤ (M : ℝ) * C_mv * (Real.exp (-c * m_val) + Real.exp (c_mv * C_m / 2) * Real.exp (-c * m_val)) := by
            gcongr
      _ = (M : ℝ) * C_minor * Real.exp (-c * m_val) := by dsimp [C_minor]; ring
      _ ≤ (M : ℝ) * C * Real.exp (-c * m_val) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hM_pos.le) (Real.exp_pos _).le
  · -- CASE 2: MAJOR ARC (1 ≤ q < Q_star)
    push Not at hminor
    have hmaj := mrt_global_major_arc_case hChal_pos (min_le_right (c_mv / 2000) (1 / 2000) : c ≤ 1 / 2000) hHal hf hf1
      hM100 hlogM16 hq1 hQ_ge2 happrox_Q rfl rfl hQs_ge1 hminor hm_nn hm_ub
      hQs_le_pret hQs7_le_M14 hM34_bd hT_log hQ94_rpow
    exact hmaj.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hM_pos.le) (Real.exp_pos _).le)

end

end Conjectures.Goldbach.Ogp07.Mrt
