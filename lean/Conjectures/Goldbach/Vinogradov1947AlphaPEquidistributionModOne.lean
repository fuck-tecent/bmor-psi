import Mathlib
import Conjectures.Goldbach.EstermannAlmostAllPolylog

namespace Conjectures.Goldbach.Vinogradov1947Aux

open Filter Topology Complex Finset MeasureTheory
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

private noncomputable def ePhase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private lemma ePhase_eq_phase (x : ℝ) : ePhase x = GoldbachMajorArc.phase x := rfl

private lemma norm_ePhase (x : ℝ) : ‖ePhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma ePhase_add (x y : ℝ) : ePhase (x + y) = ePhase x * ePhase y := by
  unfold ePhase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private lemma ePhase_int (z : ℤ) : ePhase (z : ℝ) = 1 := by
  unfold ePhase
  convert Complex.exp_int_mul_two_pi_mul_I z using 2
  push_cast
  ring

private lemma ePhase_fract_mul (k : ℕ) (x : ℝ) :
    ePhase ((k : ℝ) * Int.fract x) = ePhase ((k : ℝ) * x) := by
  have hx : (k : ℝ) * x = (k : ℝ) * Int.fract x + (((k : ℤ) * ⌊x⌋ : ℤ) : ℝ) := by
    rw [Int.fract]
    push_cast
    ring
  rw [hx, ePhase_add, ePhase_int, mul_one]

private lemma norm_ram_one_le (q : ℕ) : ‖GoldbachMajorArc.ram q 1‖ ≤ 1 := by
  induction q using Nat.recOnPrimeCoprime with
  | zero =>
      simp [GoldbachMajorArc.ram]
  | prime_pow p k hp =>
      cases k with
      | zero =>
          simp [GoldbachMajorArc.ram_one]
      | succ j =>
          rw [GoldbachMajorArc.ram_primePower p j 1 hp]
          have hnd : ¬ p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp h)
          have hnd1 : ¬ p ^ (j + 1) ∣ 1 :=
            fun h => hnd ((dvd_pow_self p (Nat.succ_ne_zero j)).trans h)
          rw [ite_eq_right hnd1]
          cases j with
          | zero => simp
          | succ m =>
              have hnd2 : ¬ p ^ (m + 1) ∣ 1 :=
                fun h => hnd ((dvd_pow_self p (Nat.succ_ne_zero m)).trans h)
              simp [hnd2]
  | coprime q r hq hr hqr ihq ihr =>
      rw [GoldbachMajorArc.ram_mul (by omega) (by omega) hqr, norm_mul]
      calc ‖GoldbachMajorArc.ram q 1‖ * ‖GoldbachMajorArc.ram r 1‖
          ≤ 1 * 1 := mul_le_mul ihq ihr (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1

private lemma norm_unitMean_le {q a : ℕ} (hq : 0 < q) (hcop : a.Coprime q) :
    ‖GoldbachMajorArc.unitMean q a‖ ≤ 1 / (q.totient : ℝ) := by
  rw [GoldbachMajorArc.unitMean_eq_ram hcop, norm_div, Complex.norm_natCast]
  have hphi : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  exact div_le_div_of_nonneg_right (norm_ram_one_le q) hphi.le

private lemma odd_le_totient_sq {q : ℕ} (hq : 0 < q) (hodd : Odd q) :
    q ≤ q.totient ^ 2 := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
      cases k with
      | zero => simp
      | succ j =>
          have hp3 : 3 ≤ p := by
            have hp2 : 2 ≤ p := hp.two_le
            have hne2 : p ≠ 2 := by
              intro h2
              subst h2
              rcases hodd with ⟨m, hm⟩
              have hd : 2 ∣ 2 ^ (j + 1) := dvd_pow_self 2 (Nat.succ_ne_zero j)
              omega
            omega
          rw [Nat.totient_prime_pow_succ hp]
          have hpow_ge : p ^ j ≤ (p ^ j) ^ 2 := by
            rw [sq]
            exact Nat.le_mul_self _
          have hpm : p ≤ (p - 1) ^ 2 := by
            have : 1 ≤ p := by omega
            zify [this]
            nlinarith
          calc p ^ (j + 1) = p ^ j * p := by rw [pow_succ]
            _ ≤ (p ^ j) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul hpow_ge hpm
            _ = (p ^ j * (p - 1)) ^ 2 := by ring
  | coprime a b ha hb hab iha ihb =>
      have ha_odd : Odd a := (Nat.odd_mul.mp hodd).1
      have hb_odd : Odd b := (Nat.odd_mul.mp hodd).2
      rw [Nat.totient_mul hab, mul_pow]
      exact Nat.mul_le_mul (iha (by omega) ha_odd) (ihb (by omega) hb_odd)

private lemma le_two_mul_totient_sq {q : ℕ} (hq : 0 < q) :
    q ≤ 2 * q.totient ^ 2 := by
  set k := q.factorization 2
  set m := q / 2 ^ k
  have hdvd : 2 ^ k ∣ q := Nat.ordProj_dvd q 2
  have hmul : 2 ^ k * m = q := Nat.mul_div_cancel' hdvd
  have hm_pos : 0 < m :=
    Nat.pos_of_ne_zero fun hm0 => by
      rw [hm0, mul_zero] at hmul
      exact hq.ne' hmul.symm
  have hnot2 : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hq.ne'
  have hm_odd : Odd m := by
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ho
    · exfalso; apply hnot2; exact ⟨r, by omega⟩
    · exact ho
  have hcop : Nat.Coprime (2 ^ k) m := by
    refine Nat.Coprime.pow_left k ?_
    exact Nat.prime_two.coprime_iff_not_dvd.mpr hnot2
  have h2pow : 2 ^ k ≤ 2 * (2 ^ k).totient ^ 2 := by
    cases k with
    | zero => simp
    | succ j =>
        rw [Nat.totient_prime_pow_succ Nat.prime_two]
        simp only [show (2 : ℕ) - 1 = 1 by rfl, mul_one]
        have h1 : 2 ^ j ≤ (2 ^ j) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
        calc 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
          _ ≤ 2 * (2 ^ j) ^ 2 := Nat.mul_le_mul_left 2 h1
  have hm_le : m ≤ m.totient ^ 2 := odd_le_totient_sq hm_pos hm_odd
  rw [← hmul, Nat.totient_mul hcop, mul_pow]
  exact (Nat.mul_le_mul h2pow hm_le).trans_eq (by ring)

private lemma irrational_fract {β : ℝ} (hβ : Irrational β) : Irrational (Int.fract β) := by
  intro ⟨r, hr⟩
  apply hβ
  refine ⟨r + ⌊β⌋, ?_⟩
  rw [Rat.cast_add, Rat.cast_intCast, hr, Int.fract_add_floor]

private lemma irrational_int_mul {α : ℝ} (hα : Irrational α) {m : ℤ} (hm : m ≠ 0) :
    Irrational ((m : ℝ) * α) := by
  intro ⟨r, hr⟩
  apply hα
  refine ⟨r / m, ?_⟩
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  rw [Rat.cast_div, Rat.cast_intCast, hr]
  field_simp [hmR]

private lemma irrational_min_rat_dist {t : ℝ} (ht : Irrational t) (Q₀ : ℕ) (hQ₀ : 2 ≤ Q₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q a : ℕ, 1 ≤ q → q < Q₀ → a ≤ q → δ ≤ |t - (a : ℝ) / q| := by
  let S : Finset (ℕ × ℕ) :=
    (Finset.Ico 1 Q₀ ×ˢ Finset.range Q₀).filter (fun p => p.2 ≤ p.1)
  have hne : S.Nonempty := by
    refine ⟨(1, 0), ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_range]
    omega
  let δ : ℝ := S.inf' hne (fun p => |t - (p.2 : ℝ) / (p.1 : ℝ)|)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
    have hne_rat : t ≠ (p.2 : ℝ) / (p.1 : ℝ) := by
      intro heq
      apply ht
      refine ⟨(p.2 : ℚ) / (p.1 : ℚ), ?_⟩
      push_cast
      exact heq.symm
    exact abs_pos.mpr (sub_ne_zero.mpr hne_rat)
  refine ⟨δ, hδ_pos, fun q a hq1 hqQ ha => ?_⟩
  have hmem : (q, a) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_range]
    omega
  exact Finset.inf'_le (fun p : ℕ × ℕ => |t - (p.2 : ℝ) / (p.1 : ℝ)|) hmem

private lemma primeSum_div_tendsto_zero {α : ℝ} (hα : Irrational α) {m : ℤ} (hm : m ≠ 0) :
    Filter.Tendsto
      (fun n : ℕ => ‖GoldbachMajorArc.primeSum n ((m : ℝ) * α)‖ / (n : ℝ))
      Filter.atTop (nhds 0) := by
  set β : ℝ := (m : ℝ) * α
  have hβ : Irrational β := irrational_int_mul hα hm
  set t : ℝ := Int.fract β
  have ht_irr : Irrational t := irrational_fract hβ
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg β, (Int.fract_lt_one β).le⟩
  have hsum_eq : ∀ n : ℕ, GoldbachMajorArc.primeSum n β = GoldbachMajorArc.primeSum n t := by
    intro n
    unfold GoldbachMajorArc.primeSum
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact (ePhase_fract_mul k β).symm
  rw [Metric.tendsto_atTop]
  intro ε hε
  let Q₀ : ℕ := ⌈32 / ε ^ 2⌉₊ + 2
  have hQ₀_ge : 2 ≤ Q₀ := by dsimp [Q₀]; omega
  obtain ⟨δ, hδ_pos, hδ⟩ := irrational_min_rat_dist ht_irr Q₀ hQ₀_ge
  have hminor_raw := GoldbachEstermann.uniformMinorSum (1 : ℝ) zero_lt_one
  have hB_eq : 2 * ⌈(1 : ℝ)⌉₊ + 16 = 18 := by norm_num
  obtain ⟨N₁, hN₁⟩ := hminor_raw
  obtain ⟨M, hM, hpref⟩ :=
    GoldbachMajorArc.Polylog.uniform_prefix_error 18 18 (by omega)
  have hsave := GoldbachMajorArc.Polylog.envelope_saving 18 18 M
  have hlog_inv : Filter.Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ (-(1 : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => ((Real.log (n : ℝ)))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    have hL : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    rw [Real.rpow_neg hL, Real.rpow_one]
  have hcut_div : Filter.Tendsto
      (fun n : ℕ => (GoldbachMajorArc.Polylog.cutoff 18 n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (4 : ℝ) ^ 18 * ((Real.log (n : ℝ)) ^ 18 / (n : ℝ)))
        Filter.atTop (nhds 0) := by
      have hl : Filter.Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 18 / (n : ℝ))
          Filter.atTop (nhds 0) := by
        simpa only [Function.comp_def, show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, Real.rpow_one] using
          ((isLittleO_log_rpow_rpow_atTop (18 : ℝ) zero_lt_one).tendsto_div_nhds_zero.comp
            (tendsto_natCast_atTop_atTop (R := ℝ)))
      simpa using hl.const_mul ((4 : ℝ) ^ 18)
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity) ?_ h0
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    have hle := GoldbachMajorArc.Polylog.cutoff_le_log 18 hn
    rw [mul_pow] at hle
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hle hn_pos.le
  have hev_cut : ∀ᶠ n : ℕ in Filter.atTop,
      (GoldbachMajorArc.Polylog.cutoff 18 n : ℝ) / (n : ℝ) < δ :=
    hcut_div.eventually (gt_mem_nhds hδ_pos)
  have hev_log : ∀ᶠ n : ℕ in Filter.atTop, (Real.log (n : ℝ)) ^ (-(1 : ℝ)) < ε :=
    hlog_inv.eventually (gt_mem_nhds hε)
  have hCpos : 0 < (1 + 2 * Real.pi) * (4 : ℝ) ^ 18 := by positivity
  have hev_save : ∀ᶠ n : ℕ in Filter.atTop,
      ((1 + 2 * Real.pi) * (4 : ℝ) ^ 18) *
        ((Real.log (n : ℝ)) ^ 18 * GoldbachMajorArc.Polylog.errorEnvelope 18 18 M n / (n : ℝ)) <
      ε / 2 := by
    have hprod : Filter.Tendsto (fun n : ℕ =>
        ((1 + 2 * Real.pi) * (4 : ℝ) ^ 18) *
          ((Real.log (n : ℝ)) ^ 18 * GoldbachMajorArc.Polylog.errorEnvelope 18 18 M n / (n : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using hsave.const_mul ((1 + 2 * Real.pi) * (4 : ℝ) ^ 18)
    exact hprod.eventually (gt_mem_nhds (by linarith))
  have hall : ∀ᶠ n : ℕ in Filter.atTop,
      ‖GoldbachMajorArc.primeSum n β‖ / (n : ℝ) < ε := by
    filter_upwards [Filter.eventually_ge_atTop (max N₁ 3), hpref, hev_cut, hev_log, hev_save] with
      n hn hpref_n hcut_n hlog_n hsave_n
    have hnN1 : N₁ ≤ n := (le_max_left _ _).trans hn
    have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [hsum_eq n]
    let Q := GoldbachMajorArc.Polylog.cutoff 18 n
    let arcs : Set ℝ :=
      {x : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |x - (a : ℝ) / q| ≤ (Q : ℝ) / ((q : ℝ) * n)}
    by_cases harc : t ∈ arcs
    · rcases harc with ⟨q, a, hq1, hqQ, haq, hcop, happrox⟩
      have hq_pos : 0 < q := by omega
      have hq_ge_Q0 : Q₀ ≤ q := by
        by_contra hlt
        push Not at hlt
        have hd1 : δ ≤ |t - (a : ℝ) / q| := hδ q a hq1 hlt haq
        have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have hdiv : (Q : ℝ) / ((q : ℝ) * (n : ℝ)) ≤ (Q : ℝ) / (n : ℝ) := by
          apply div_le_div_of_nonneg_left (Nat.cast_nonneg Q) hn_pos
          nlinarith
        linarith
      set η : ℝ := t - (a : ℝ) / (q : ℝ)
      have ht_eq : t = (a : ℝ) / (q : ℝ) + η := by dsimp [η]; ring
      have hη : |η| ≤ (Q : ℝ) / ((q : ℝ) * (n : ℝ)) := happrox
      have harc_err :=
        GoldbachMajorArc.Polylog.rational_arc_error (Q := Q) (n := n) (q := q) (a := a)
          (by omega) hq_pos hη
      rw [← ht_eq] at harc_err
      have hpe := hpref_n q a hq_pos hqQ
      have henv_nn : 0 ≤ GoldbachMajorArc.Polylog.errorEnvelope 18 18 M n := by
        unfold GoldbachMajorArc.Polylog.errorEnvelope; positivity
      have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have hQR_ge : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
      have hcut_log : (Q : ℝ) ≤ (4 : ℝ) ^ 18 * (Real.log (n : ℝ)) ^ 18 := by
        have := GoldbachMajorArc.Polylog.cutoff_le_log 18 (by omega : 2 ≤ n)
        simpa [Q, mul_pow] using this
      have herr_bound :
          ‖GoldbachMajorArc.primeSum n t -
            GoldbachMajorArc.unitMean q a * GoldbachMajorArc.kernel n η‖ / (n : ℝ) < ε / 2 := by
        have h1 :
            GoldbachMajorArc.prefixError n ((a : ℝ) / q) (GoldbachMajorArc.unitMean q a) *
              (1 + 2 * Real.pi * ((Q : ℝ) / q)) ≤
            ((1 + 2 * Real.pi) * (4 : ℝ) ^ 18) *
              ((Real.log (n : ℝ)) ^ 18 * GoldbachMajorArc.Polylog.errorEnvelope 18 18 M n) := by
          calc GoldbachMajorArc.prefixError n ((a : ℝ) / q) (GoldbachMajorArc.unitMean q a) *
                (1 + 2 * Real.pi * ((Q : ℝ) / q))
              ≤ ((q : ℝ) * GoldbachMajorArc.Polylog.errorEnvelope 18 18 M n) *
                  (1 + 2 * Real.pi * ((Q : ℝ) / q)) :=
                mul_le_mul_of_nonneg_right hpe (by positivity)
            _ = ((q : ℝ) + 2 * Real.pi * (Q : ℝ)) *
                  GoldbachMajorArc.Polylog.errorEnvelope 18 18 M n := by
                field_simp [hqR_pos.ne']
            _ ≤ ((1 + 2 * Real.pi) * (Q : ℝ)) *
                  GoldbachMajorArc.Polylog.errorEnvelope 18 18 M n := by
                apply mul_le_mul_of_nonneg_right _ henv_nn
                linarith
            _ ≤ ((1 + 2 * Real.pi) * ((4 : ℝ) ^ 18 * (Real.log (n : ℝ)) ^ 18)) *
                  GoldbachMajorArc.Polylog.errorEnvelope 18 18 M n := by
                apply mul_le_mul_of_nonneg_right _ henv_nn
                exact mul_le_mul_of_nonneg_left hcut_log (by positivity)
            _ = ((1 + 2 * Real.pi) * (4 : ℝ) ^ 18) *
                  ((Real.log (n : ℝ)) ^ 18 * GoldbachMajorArc.Polylog.errorEnvelope 18 18 M n) := by
                ring
        calc ‖GoldbachMajorArc.primeSum n t -
                GoldbachMajorArc.unitMean q a * GoldbachMajorArc.kernel n η‖ / (n : ℝ)
            ≤ (((1 + 2 * Real.pi) * (4 : ℝ) ^ 18) *
                ((Real.log (n : ℝ)) ^ 18 * GoldbachMajorArc.Polylog.errorEnvelope 18 18 M n)) /
                (n : ℝ) :=
              div_le_div_of_nonneg_right (harc_err.trans h1) hn_pos.le
          _ = ((1 + 2 * Real.pi) * (4 : ℝ) ^ 18) *
                ((Real.log (n : ℝ)) ^ 18 * GoldbachMajorArc.Polylog.errorEnvelope 18 18 M n /
                  (n : ℝ)) := by ring
          _ < ε / 2 := hsave_n
      have hkern : ‖GoldbachMajorArc.kernel n η‖ ≤ (n : ℝ) + 1 := by
        unfold GoldbachMajorArc.kernel
        calc ‖∑ k ∈ Finset.range (n + 1), GoldbachMajorArc.phase ((k : ℝ) * η)‖
            ≤ ∑ k ∈ Finset.range (n + 1), ‖GoldbachMajorArc.phase ((k : ℝ) * η)‖ :=
              norm_sum_le _ _
          _ = ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) := by
              refine Finset.sum_congr rfl fun k _ => Complex.norm_exp_ofReal_mul_I _
          _ = (n : ℝ) + 1 := by simp
      have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq_pos)
      have hphi_sq : (Q₀ : ℝ) ≤ 2 * (q.totient : ℝ) ^ 2 := by
        have hnat : Q₀ ≤ 2 * q.totient ^ 2 := hq_ge_Q0.trans (le_two_mul_totient_sq hq_pos)
        exact_mod_cast hnat
      have hQ0_lb : 32 / ε ^ 2 < (Q₀ : ℝ) := by
        have h1 : 32 / ε ^ 2 ≤ (⌈32 / ε ^ 2⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈32 / ε ^ 2⌉₊ : ℝ) + 2 = (Q₀ : ℝ) := by dsimp [Q₀]; push_cast; ring
        linarith
      have hphi_lb : 4 / ε < (q.totient : ℝ) := by
        have hsq_lt : (4 / ε) ^ 2 < (q.totient : ℝ) ^ 2 := by
          have : (4 / ε) ^ 2 = (32 / ε ^ 2) / 2 := by ring
          linarith
        nlinarith [show 0 < 4 / ε by positivity]
      have hmain_bound :
          ‖GoldbachMajorArc.unitMean q a * GoldbachMajorArc.kernel n η‖ / (n : ℝ) < ε / 2 := by
        have h1 : ‖GoldbachMajorArc.unitMean q a * GoldbachMajorArc.kernel n η‖ ≤
            ((n : ℝ) + 1) / (q.totient : ℝ) := by
          rw [norm_mul]
          calc ‖GoldbachMajorArc.unitMean q a‖ * ‖GoldbachMajorArc.kernel n η‖
              ≤ (1 / (q.totient : ℝ)) * ((n : ℝ) + 1) :=
                mul_le_mul (norm_unitMean_le hq_pos hcop) hkern (norm_nonneg _) (by positivity)
            _ = ((n : ℝ) + 1) / (q.totient : ℝ) := by ring
        have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          linarith
        have h2 : ((n : ℝ) + 1) / (q.totient : ℝ) / (n : ℝ) ≤ 2 / (q.totient : ℝ) := by
          rw [div_div, mul_comm (q.totient : ℝ) (n : ℝ), ← div_div]
          have : ((n : ℝ) + 1) / (n : ℝ) ≤ 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
          exact div_le_div_of_nonneg_right this hphi_pos.le
        have h3 : 2 / (q.totient : ℝ) < ε / 2 := by
          rw [div_lt_iff₀ hphi_pos]
          calc (2 : ℝ) = (ε / 2) * (4 / ε) := by field_simp [hε.ne']; ring
            _ < (ε / 2) * (q.totient : ℝ) :=
              mul_lt_mul_of_pos_left hphi_lb (by linarith)
        exact (div_le_div_of_nonneg_right h1 hn_pos.le).trans_lt (h2.trans_lt h3)
      have htri := norm_le_norm_sub_add (GoldbachMajorArc.primeSum n t)
        (GoldbachMajorArc.unitMean q a * GoldbachMajorArc.kernel n η)
      have hdiv_tri : ‖GoldbachMajorArc.primeSum n t‖ / (n : ℝ) ≤
          ‖GoldbachMajorArc.primeSum n t -
            GoldbachMajorArc.unitMean q a * GoldbachMajorArc.kernel n η‖ / (n : ℝ) +
          ‖GoldbachMajorArc.unitMean q a * GoldbachMajorArc.kernel n η‖ / (n : ℝ) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right htri hn_pos.le
      linarith
    · have hmin := (hN₁ n hnN1 t ht_mem (by simpa [hB_eq, Q, arcs, GoldbachMajorArc.Polylog.cutoff] using harc)).2
      have hmin' : ‖GoldbachMajorArc.primeSum n t‖ ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ (-(1 : ℝ)) :=
        hmin
      have hdiv : ‖GoldbachMajorArc.primeSum n t‖ / (n : ℝ) ≤ (Real.log (n : ℝ)) ^ (-(1 : ℝ)) :=
        (div_le_iff₀ hn_pos).mpr (by linarith)
      exact hdiv.trans_lt hlog_n
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hall
  refine ⟨N₀, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hN₀ n hn

private lemma prime_card_lower_eventually :
    ∀ᶠ N : ℕ in Filter.atTop,
      (1 / 2 : ℝ) * (N : ℝ) / Real.log (N : ℝ) ≤
        (((Finset.Icc 2 N).filter Nat.Prime).card : ℝ) := by
  obtain ⟨M, _hM, hpref⟩ := GoldbachMajorArc.Polylog.uniform_prefix_error 1 1 (by omega)
  have hsave := GoldbachMajorArc.Polylog.envelope_saving 1 1 M
  have henv_div : Filter.Tendsto
      (fun n : ℕ => GoldbachMajorArc.Polylog.errorEnvelope 1 1 M n / (n : ℝ))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => by
        unfold GoldbachMajorArc.Polylog.errorEnvelope; positivity) ?_ hsave
    filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with n hn
    have hL1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have h3 : Real.exp 1 ≤ (n : ℝ) := by
        have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) h3
    have henv_nn : 0 ≤ GoldbachMajorArc.Polylog.errorEnvelope 1 1 M n := by
      unfold GoldbachMajorArc.Polylog.errorEnvelope; positivity
    have hmul : GoldbachMajorArc.Polylog.errorEnvelope 1 1 M n ≤
        (Real.log (n : ℝ)) ^ 1 * GoldbachMajorArc.Polylog.errorEnvelope 1 1 M n := by
      rw [pow_one]
      exact le_mul_of_one_le_left henv_nn hL1
    exact div_le_div_of_nonneg_right hmul (Nat.cast_nonneg n)
  have hev_small : ∀ᶠ n : ℕ in Filter.atTop,
      GoldbachMajorArc.Polylog.errorEnvelope 1 1 M n / (n : ℝ) ≤ 1 / 2 :=
    henv_div.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [Filter.eventually_ge_atTop (3 : ℕ), hpref, hev_small] with N hN hpref_N hsmall_N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hcut1 : 1 ≤ GoldbachMajorArc.Polylog.cutoff 1 N := by
    unfold GoldbachMajorArc.Polylog.cutoff
    rw [pow_one]
    exact Nat.le_log_of_pow_le (by decide) (by omega)
  have hpe1 := hpref_N 1 0 zero_lt_one hcut1
  have hunit1 : GoldbachMajorArc.unitMean 1 0 = 1 := by
    simp [GoldbachMajorArc.unitMean, GoldbachMajorArc.phase]
  have hcenter : ∑ k ∈ Finset.range (N + 1),
      GoldbachMajorArc.centerErrorTerm ((0 : ℕ) / (1 : ℕ)) (GoldbachMajorArc.unitMean 1 0) k =
      ((∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) : ℝ) : ℂ) -
        ((N + 1 : ℕ) : ℂ) := by
    rw [hunit1]
    simp only [GoldbachMajorArc.centerErrorTerm, Nat.cast_zero, Nat.cast_one, zero_div, mul_zero,
      GoldbachMajorArc.phase, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    congr 1
    rw [Complex.ofReal_sum]
    have hzero01 : ∀ k ∈ Finset.range (N + 1),
        (GoldbachMajorArc.primeWeight k : ℂ) =
          if k ∈ (Finset.Icc 2 N).filter Nat.Prime then (Real.log (k : ℝ) : ℂ) else 0 := by
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      unfold GoldbachMajorArc.primeWeight
      by_cases hp : Nat.Prime k
      · have hk2 : 2 ≤ k := hp.two_le
        simp [hp, Finset.mem_filter, Finset.mem_Icc, hk2, hkN]
      · simp [hp, Finset.mem_filter]
    rw [Finset.sum_congr rfl hzero01, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨by omega, ⟨by omega, h2⟩, hp⟩
  have hnorm_le : ‖((∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) : ℝ) : ℂ) -
      ((N + 1 : ℕ) : ℂ)‖ ≤ GoldbachMajorArc.Polylog.errorEnvelope 1 1 M N := by
    have hsup : ‖∑ k ∈ Finset.range (N + 1),
        GoldbachMajorArc.centerErrorTerm ((0 : ℕ) / (1 : ℕ)) (GoldbachMajorArc.unitMean 1 0) k‖ ≤
        GoldbachMajorArc.prefixError N ((0 : ℕ) / (1 : ℕ)) (GoldbachMajorArc.unitMean 1 0) :=
      Finset.le_sup' (fun m => ‖∑ k ∈ Finset.range m,
        GoldbachMajorArc.centerErrorTerm ((0 : ℕ) / (1 : ℕ)) (GoldbachMajorArc.unitMean 1 0) k‖)
        (Finset.mem_range.mpr (by omega))
    rw [hcenter] at hsup
    have hpe1' : GoldbachMajorArc.prefixError N ((0 : ℕ) / (1 : ℕ)) (GoldbachMajorArc.unitMean 1 0) ≤
        GoldbachMajorArc.Polylog.errorEnvelope 1 1 M N := by
      simpa using hpe1
    exact hsup.trans hpe1'
  have habs_le : |(∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ)) - ((N + 1 : ℕ) : ℝ)| ≤
      (1 / 2 : ℝ) * (N : ℝ) := by
    have h1 : ‖(((∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ)) -
        ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ)‖ =
        |(∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ)) - ((N + 1 : ℕ) : ℝ)| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have h2 : GoldbachMajorArc.Polylog.errorEnvelope 1 1 M N ≤ (1 / 2 : ℝ) * (N : ℝ) :=
      (div_le_iff₀ hN_pos).mp hsmall_N
    rw [Complex.ofReal_sub, Complex.ofReal_natCast] at h1
    linarith
  have htheta_lb : (1 / 2 : ℝ) * (N : ℝ) ≤
      ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) := by
    have hlow := (abs_le.mp habs_le).1
    push_cast at hlow
    linarith
  have htheta_ub : ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) ≤
      (((Finset.Icc 2 N).filter Nat.Prime).card : ℝ) * Real.log (N : ℝ) := by
    calc ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ)
        ≤ ∑ _p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (N : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpIcc := (Finset.mem_filter.mp hp).1
          have hp_pos : (0 : ℝ) < (p : ℝ) := by
            have := (Finset.mem_Icc.mp hpIcc).1; exact_mod_cast (by omega : 0 < p)
          have hp_le : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hpIcc).2
          exact Real.log_le_log hp_pos hp_le
      _ = (((Finset.Icc 2 N).filter Nat.Prime).card : ℝ) * Real.log (N : ℝ) := by
          simp
  exact (div_le_iff₀ hL_pos).mpr (htheta_lb.trans htheta_ub)

private lemma abel_sum_Ioc_complex (A : ℕ → ℂ) (b : ℕ → ℝ) (M N : ℕ) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ioc M N, (A n - A (n - 1)) * (b n : ℂ) =
      A N * (b (N + 1) : ℂ) - A M * (b (M + 1) : ℂ) +
        ∑ n ∈ Finset.Ioc M N, A n * ((b n - b (n + 1) : ℝ) : ℂ) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ k _hMk ih =>
      have hsplit : Finset.Ioc M (k + 1) = insert (k + 1) (Finset.Ioc M k) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnm : k + 1 ∉ Finset.Ioc M k := by simp
      rw [hsplit, Finset.sum_insert hnm, Finset.sum_insert hnm, ih]
      simp only [Nat.add_sub_cancel, Complex.ofReal_sub]
      ring

private lemma abel_sum_Ioc_real (A b : ℕ → ℝ) (M N : ℕ) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ioc M N, (A n - A (n - 1)) * b n =
      A N * b (N + 1) - A M * b (M + 1) +
        ∑ n ∈ Finset.Ioc M N, A n * (b n - b (n + 1)) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ k _hMk ih =>
      have hsplit : Finset.Ioc M (k + 1) = insert (k + 1) (Finset.Ioc M k) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnm : k + 1 ∉ Finset.Ioc M k := by simp
      rw [hsplit, Finset.sum_insert hnm, Finset.sum_insert hnm, ih]
      simp only [Nat.add_sub_cancel]
      ring

private lemma sum_inv_log_bound {N : ℕ} (hN : 4 ≤ N) :
    ∑ k ∈ Finset.Ioc 1 N, ((Real.log (k : ℝ)))⁻¹ ≤
      Real.sqrt (N : ℝ) / Real.log 2 + 2 * (N : ℝ) / Real.log (N : ℝ) := by
  set M := Nat.sqrt N
  have hM1 : 1 ≤ M := Nat.le_sqrt.mpr (by omega)
  have hMN : M ≤ N := Nat.sqrt_le_self N
  have hsplit : Finset.Ioc 1 N = Finset.Ioc 1 M ∪ Finset.Ioc M N := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ioc 1 M) (Finset.Ioc M N) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_Ioc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpart1 : ∑ k ∈ Finset.Ioc 1 M, ((Real.log (k : ℝ)))⁻¹ ≤ Real.sqrt (N : ℝ) / Real.log 2 := by
    calc ∑ k ∈ Finset.Ioc 1 M, ((Real.log (k : ℝ)))⁻¹
        ≤ ∑ _k ∈ Finset.Ioc 1 M, ((Real.log 2))⁻¹ := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
            have := (Finset.mem_Ioc.mp hk).1; exact_mod_cast (by omega : 2 ≤ k)
          exact inv_anti₀ hlog2 (Real.log_le_log (by norm_num) hk2)
      _ = ((Finset.Ioc 1 M).card : ℝ) * ((Real.log 2))⁻¹ := by simp
      _ ≤ (M : ℝ) * ((Real.log 2))⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hlog2.le)
          have hcard : (Finset.Ioc 1 M).card ≤ M := by simp
          exact_mod_cast hcard
      _ ≤ Real.sqrt (N : ℝ) * ((Real.log 2))⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hlog2.le)
          have hsq : (M : ℝ) ^ 2 ≤ (N : ℝ) := by
            have : M * M ≤ N := Nat.sqrt_le N
            rw [sq]; exact_mod_cast this
          exact (Real.le_sqrt (Nat.cast_nonneg M) (Nat.cast_nonneg N)).mpr hsq
      _ = Real.sqrt (N : ℝ) / Real.log 2 := by rw [div_eq_mul_inv]
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hpart2 : ∑ k ∈ Finset.Ioc M N, ((Real.log (k : ℝ)))⁻¹ ≤ 2 * (N : ℝ) / Real.log (N : ℝ) := by
    calc ∑ k ∈ Finset.Ioc M N, ((Real.log (k : ℝ)))⁻¹
        ≤ ∑ _k ∈ Finset.Ioc M N, 2 / Real.log (N : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkM : M + 1 ≤ k := (Finset.mem_Ioc.mp hk).1
          have hsqrt_le : Real.sqrt (N : ℝ) ≤ (k : ℝ) := by
            have hlt : N < (M + 1) * (M + 1) := Nat.lt_succ_sqrt N
            have hle : (N : ℝ) ≤ ((k : ℝ)) ^ 2 := by
              have h1 : N ≤ k * k := by nlinarith
              rw [sq]; exact_mod_cast h1
            exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg k, hle⟩
          have hlog_ge : Real.log (N : ℝ) / 2 ≤ Real.log (k : ℝ) := by
            have h1 := Real.log_le_log (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N)))
              hsqrt_le
            rwa [Real.log_sqrt (Nat.cast_nonneg N)] at h1
          have hinv := inv_anti₀ (by linarith : 0 < Real.log (N : ℝ) / 2) hlog_ge
          simpa [inv_div] using hinv
      _ = ((Finset.Ioc M N).card : ℝ) * (2 / Real.log (N : ℝ)) := by simp
      _ ≤ (N : ℝ) * (2 / Real.log (N : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hcard : (Finset.Ioc M N).card ≤ N := by simp
          exact_mod_cast hcard
      _ = 2 * (N : ℝ) / Real.log (N : ℝ) := by ring
  linarith

private lemma unweighted_weyl_sum_tendsto_zero {α : ℝ} (hα : Irrational α) {m : ℤ} (hm : m ≠ 0) :
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, ePhase ((m : ℝ) * (α * (p : ℝ)))) /
          ((((Finset.Icc 2 N).filter Nat.Prime).card : ℝ) : ℂ))
      Filter.atTop (nhds 0) := by
  set β : ℝ := (m : ℝ) * α
  let S : ℕ → ℂ := fun k => GoldbachMajorArc.primeSum k β
  have hS0 : Filter.Tendsto (fun k : ℕ => ‖S k‖ / (k : ℝ)) Filter.atTop (nhds 0) :=
    primeSum_div_tendsto_zero hα hm
  have hS1 : S 1 = 0 := by
    simp [S, GoldbachMajorArc.primeSum, GoldbachMajorArc.primeWeight, Finset.sum_range_succ]
  have hSdiff : ∀ k : ℕ, 2 ≤ k →
      S k - S (k - 1) = (GoldbachMajorArc.primeWeight k : ℂ) * ePhase ((k : ℝ) * β) := by
    intro k hk
    dsimp [S, GoldbachMajorArc.primeSum]
    have hkeq : k - 1 + 1 = k := by omega
    rw [Finset.sum_range_succ, hkeq, add_sub_cancel_left]
    rfl
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := ε / 10
  have hη : 0 < η := by dsimp [η]; linarith
  have hS_ev := Metric.tendsto_atTop.mp hS0 η hη
  obtain ⟨K₀, hK₀⟩ := hS_ev
  set K : ℕ := max K₀ 2
  have hK_ge2 : 2 ≤ K := le_max_right _ _
  have hS_le : ∀ k : ℕ, K ≤ k → ‖S k‖ ≤ η * (k : ℝ) := by
    intro k hk
    have hk0 : K₀ ≤ k := (le_max_left _ _).trans hk
    have hdist := hK₀ k hk0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact ((div_lt_iff₀ hk_pos).mp hdist).le
  let C₀ : ℝ :=
    ∑ k ∈ Finset.Ioc 1 K, ‖S k‖ * (((Real.log (k : ℝ)))⁻¹ - ((Real.log ((k + 1 : ℕ) : ℝ)))⁻¹)
  have hC₀_nn : 0 ≤ C₀ := by
    refine Finset.sum_nonneg fun k hk => ?_
    have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hle : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast Nat.le_succ k)
    have hsub : 0 ≤ ((Real.log (k : ℝ)))⁻¹ - ((Real.log ((k + 1 : ℕ) : ℝ)))⁻¹ :=
      sub_nonneg.mpr (inv_anti₀ hlogk hle)
    exact mul_nonneg (norm_nonneg _) hsub
  have hlog_over_N : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.rpow_one] using
      ((isLittleO_log_rpow_rpow_atTop (1 : ℝ) zero_lt_one).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hsqrt_log_over_N : Filter.Tendsto
      (fun N : ℕ => Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.rpow_one] using
        ((isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
          (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [Real.sqrt_eq_rpow]
    have hmul : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have hsp : (N : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
    field_simp [hsp]
    rw [sq, hmul]
  have hev_const : ∀ᶠ N : ℕ in Filter.atTop,
      (C₀ + η / Real.log 2) * (Real.log (N : ℝ) / (N : ℝ)) < η / 2 := by
    have ht : Filter.Tendsto (fun N : ℕ => (C₀ + η / Real.log 2) * (Real.log (N : ℝ) / (N : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using hlog_over_N.const_mul (C₀ + η / Real.log 2)
    exact ht.eventually (gt_mem_nhds (by linarith))
  have hev_sqrt : ∀ᶠ N : ℕ in Filter.atTop,
      (η / Real.log 2) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (N : ℝ)) < η / 2 := by
    have ht : Filter.Tendsto
        (fun N : ℕ => (η / Real.log 2) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (N : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using hsqrt_log_over_N.const_mul (η / Real.log 2)
    exact ht.eventually (gt_mem_nhds (by linarith))
  have hall : ∀ᶠ N : ℕ in Filter.atTop,
      dist
        ((∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, ePhase ((m : ℝ) * (α * (p : ℝ)))) /
          ((((Finset.Icc 2 N).filter Nat.Prime).card : ℝ) : ℂ))
        0 < ε := by
    filter_upwards [Filter.eventually_ge_atTop (max K 4), prime_card_lower_eventually,
      hev_const, hev_sqrt] with N hN hpi_lb hconst_N hsqrt_N
    have hNK : K ≤ N := (le_max_left _ _).trans hN
    have hN4 : 4 ≤ N := (le_max_right _ _).trans hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let b : ℕ → ℝ := fun k => ((Real.log (k : ℝ)))⁻¹
    have hsum_eq : ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, ePhase ((m : ℝ) * (α * (p : ℝ))) =
        ∑ k ∈ Finset.Ioc 1 N, (S k - S (k - 1)) * (b k : ℂ) := by
      have hIcc : Finset.Icc 2 N = Finset.Ioc 1 N := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [hIcc, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
      rw [hSdiff k hk2]
      by_cases hp : Nat.Prime k
      · simp only [hp, ite_true, GoldbachMajorArc.primeWeight]
        have hlk : Real.log (k : ℝ) ≠ 0 :=
          (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
        have hlkC : ((Real.log (k : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlk
        have harg : (m : ℝ) * (α * (k : ℝ)) = (k : ℝ) * β := by dsimp [β]; ring
        rw [harg]
        dsimp [b]
        rw [Complex.ofReal_inv]
        field_simp [hlkC]
      · simp [hp, GoldbachMajorArc.primeWeight]
    rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _), hsum_eq, abel_sum_Ioc_complex S b 1 N (by omega),
      hS1, zero_mul, sub_zero]
    have hterm1 : ‖S N * (b (N + 1) : ℂ)‖ ≤ η * ((N : ℝ) / Real.log (N : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hlogN1 : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < N + 1))
      have hb_nn : 0 ≤ b (N + 1) := inv_nonneg.mpr hlogN1.le
      rw [abs_of_nonneg hb_nn]
      have hb_le : b (N + 1) ≤ ((Real.log (N : ℝ)))⁻¹ :=
        inv_anti₀ hlogN (Real.log_le_log hNpos (by exact_mod_cast Nat.le_succ N))
      calc ‖S N‖ * b (N + 1)
          ≤ (η * (N : ℝ)) * ((Real.log (N : ℝ)))⁻¹ :=
            mul_le_mul (hS_le N hNK) hb_le hb_nn (by positivity)
        _ = η * ((N : ℝ) / Real.log (N : ℝ)) := by rw [div_eq_mul_inv]; ring
    have hsplit_Ioc : Finset.Ioc 1 N = Finset.Ioc 1 K ∪ Finset.Ioc K N := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj_Ioc : Disjoint (Finset.Ioc 1 K) (Finset.Ioc K N) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_Ioc] at h1 h2; omega
    have hb_diff_nn : ∀ k : ℕ, 2 ≤ k → 0 ≤ b k - b (k + 1) := by
      intro k hk
      have hlk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      exact sub_nonneg.mpr (inv_anti₀ hlk (Real.log_le_log (by exact_mod_cast (by omega : 0 < k))
        (by exact_mod_cast Nat.le_succ k)))
    have habel_id : ∑ k ∈ Finset.Ioc 1 N, (k : ℝ) * (b k - b (k + 1)) ≤
        1 / Real.log 2 + ∑ k ∈ Finset.Ioc 1 N, b k := by
      have hid := abel_sum_Ioc_real (fun k => (k : ℝ)) b 1 N (by omega)
      have hlhs : ∑ k ∈ Finset.Ioc 1 N, ((k : ℝ) - ((k - 1 : ℕ) : ℝ)) * b k =
          ∑ k ∈ Finset.Ioc 1 N, b k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
        rw [Nat.cast_sub hk1, Nat.cast_one]
        ring
      rw [hlhs] at hid
      have hN_nn : 0 ≤ (N : ℝ) * b (N + 1) := by
        have : 0 ≤ b (N + 1) := inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 1)))
        positivity
      have hb2 : (1 : ℝ) * b (1 + 1) = 1 / Real.log 2 := by
        dsimp [b]; norm_num [one_div]
      simp only [Nat.cast_one] at hid
      linarith
    have hterm2 : ‖∑ k ∈ Finset.Ioc 1 N, S k * ((b k - b (k + 1) : ℝ) : ℂ)‖ ≤
        C₀ + η * (1 / Real.log 2 + Real.sqrt (N : ℝ) / Real.log 2 +
          2 * (N : ℝ) / Real.log (N : ℝ)) := by
      calc ‖∑ k ∈ Finset.Ioc 1 N, S k * ((b k - b (k + 1) : ℝ) : ℂ)‖
          ≤ ∑ k ∈ Finset.Ioc 1 N, ‖S k * ((b k - b (k + 1) : ℝ) : ℂ)‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.Ioc 1 N, ‖S k‖ * (b k - b (k + 1)) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb_diff_nn k hk2)]
        _ = (∑ k ∈ Finset.Ioc 1 K, ‖S k‖ * (b k - b (k + 1))) +
            (∑ k ∈ Finset.Ioc K N, ‖S k‖ * (b k - b (k + 1))) := by
            rw [hsplit_Ioc, Finset.sum_union hdisj_Ioc]
        _ ≤ C₀ + ∑ k ∈ Finset.Ioc K N, (η * (k : ℝ)) * (b k - b (k + 1)) := by
            apply add_le_add le_rfl
            refine Finset.sum_le_sum fun k hk => ?_
            have hkK : K ≤ k := (Finset.mem_Ioc.mp hk).1.le
            have hk2 : 2 ≤ k := hK_ge2.trans hkK
            exact mul_le_mul_of_nonneg_right (hS_le k hkK) (hb_diff_nn k hk2)
        _ ≤ C₀ + ∑ k ∈ Finset.Ioc 1 N, (η * (k : ℝ)) * (b k - b (k + 1)) := by
            apply add_le_add le_rfl
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk => by simp only [Finset.mem_Ioc] at hk ⊢; omega) ?_
            intro k hk _
            have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
            exact mul_nonneg (by positivity) (hb_diff_nn k hk2)
        _ = C₀ + η * ∑ k ∈ Finset.Ioc 1 N, (k : ℝ) * (b k - b (k + 1)) := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ C₀ + η * (1 / Real.log 2 +
              (Real.sqrt (N : ℝ) / Real.log 2 + 2 * (N : ℝ) / Real.log (N : ℝ))) := by
            apply add_le_add le_rfl
            exact mul_le_mul_of_nonneg_left (habel_id.trans (add_le_add le_rfl (sum_inv_log_bound hN4))) hη.le
        _ = C₀ + η * (1 / Real.log 2 + Real.sqrt (N : ℝ) / Real.log 2 +
              2 * (N : ℝ) / Real.log (N : ℝ)) := by ring
    have hnum_lt : ‖S N * (b (N + 1) : ℂ) +
        ∑ k ∈ Finset.Ioc 1 N, S k * ((b k - b (k + 1) : ℝ) : ℂ)‖ <
        4 * η * ((N : ℝ) / Real.log (N : ℝ)) := by
      have h1 : C₀ + η / Real.log 2 < (η / 2) * ((N : ℝ) / Real.log (N : ℝ)) := by
        have hlt := (mul_lt_mul_iff_left₀ (div_pos hNpos hlogN)).mpr hconst_N
        have heq : (N : ℝ) / Real.log (N : ℝ) *
            ((C₀ + η / Real.log 2) * (Real.log (N : ℝ) / (N : ℝ))) = C₀ + η / Real.log 2 := by
          field_simp [hNpos.ne', hlogN.ne']
        linarith
      have h2 : η * (Real.sqrt (N : ℝ) / Real.log 2) <
          (η / 2) * ((N : ℝ) / Real.log (N : ℝ)) := by
        have hlt := (mul_lt_mul_iff_left₀ (div_pos hNpos hlogN)).mpr hsqrt_N
        have heq : (N : ℝ) / Real.log (N : ℝ) *
            ((η / Real.log 2) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (N : ℝ))) =
            η * (Real.sqrt (N : ℝ) / Real.log 2) := by
          field_simp [hNpos.ne', hlogN.ne', hlog2.ne']
        linarith
      have htri := norm_add_le (S N * (b (N + 1) : ℂ))
        (∑ k ∈ Finset.Ioc 1 N, S k * ((b k - b (k + 1) : ℝ) : ℂ))
      have hsum_alg : η * ((N : ℝ) / Real.log (N : ℝ)) +
          (C₀ + η * (1 / Real.log 2 + Real.sqrt (N : ℝ) / Real.log 2 +
            2 * (N : ℝ) / Real.log (N : ℝ))) =
          3 * η * ((N : ℝ) / Real.log (N : ℝ)) + (C₀ + η / Real.log 2) +
            η * (Real.sqrt (N : ℝ) / Real.log 2) := by ring
      linarith
    have hden_pos : 0 < (((Finset.Icc 2 N).filter Nat.Prime).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hpi_lb
    have hdiv_lt :
        ‖S N * (b (N + 1) : ℂ) +
          ∑ k ∈ Finset.Ioc 1 N, S k * ((b k - b (k + 1) : ℝ) : ℂ)‖ /
          (((Finset.Icc 2 N).filter Nat.Prime).card : ℝ) <
        4 * η * ((N : ℝ) / Real.log (N : ℝ)) /
          ((1 / 2 : ℝ) * (N : ℝ) / Real.log (N : ℝ)) := by
      calc ‖S N * (b (N + 1) : ℂ) +
            ∑ k ∈ Finset.Ioc 1 N, S k * ((b k - b (k + 1) : ℝ) : ℂ)‖ /
            (((Finset.Icc 2 N).filter Nat.Prime).card : ℝ)
          < 4 * η * ((N : ℝ) / Real.log (N : ℝ)) /
            (((Finset.Icc 2 N).filter Nat.Prime).card : ℝ) :=
            div_lt_div_of_pos_right hnum_lt hden_pos
        _ ≤ 4 * η * ((N : ℝ) / Real.log (N : ℝ)) /
            ((1 / 2 : ℝ) * (N : ℝ) / Real.log (N : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpi_lb
    have hsimp : 4 * η * ((N : ℝ) / Real.log (N : ℝ)) /
        ((1 / 2 : ℝ) * (N : ℝ) / Real.log (N : ℝ)) = 8 * η := by
      field_simp [hNpos.ne', hlogN.ne']
      ring
    have h8 : 8 * η < ε := by dsimp [η]; linarith
    linarith [hdiv_lt, hsimp, h8]
  exact Filter.eventually_atTop.mp hall

private lemma integral_fourier_one (m : ℤ) :
    ∫ x in (0 : ℝ)..1, @fourier 1 m (x : AddCircle (1 : ℝ)) =
      if m = 0 then (1 : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · simp only [hm, ite_false]
    have hfn : ∀ x : ℝ, @fourier 1 m (x : AddCircle (1 : ℝ)) =
        Complex.exp (((2 * Real.pi * Complex.I * (m : ℂ)) : ℂ) * (x : ℂ)) := by
      intro x
      rw [fourier_coe_apply]
      congr 1
      simp only [Complex.ofReal_one, div_one]
    simp_rw [hfn]
    have hc : (2 * Real.pi * Complex.I * (m : ℂ)) ≠ 0 := by
      apply mul_ne_zero
      · apply mul_ne_zero
        · apply mul_ne_zero
          · norm_num
          · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        · exact Complex.I_ne_zero
      · exact Int.cast_ne_zero.mpr hm
    rw [integral_exp_mul_complex hc]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ)) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I m using 2
      ring
    rw [hexp, sub_self, zero_div]

private lemma weyl_continuous_tendsto {α : ℝ} (hα : Irrational α) (s : ℝ)
    (f : C(AddCircle (1 : ℝ), ℂ)) :
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
          f (((α * (p : ℝ) - s : ℝ) : AddCircle (1 : ℝ)))) /
          ((((Finset.Icc 2 N).filter Nat.Prime).card : ℝ) : ℂ))
      Filter.atTop
      (nhds (∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ)))) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let μ : ℕ → C(AddCircle (1 : ℝ), ℂ) → ℂ := fun N g =>
    (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
      g (((α * (p : ℝ) - s : ℝ) : AddCircle (1 : ℝ)))) /
      ((((Finset.Icc 2 N).filter Nat.Prime).card : ℝ) : ℂ)
  let I : C(AddCircle (1 : ℝ), ℂ) → ℂ := fun g =>
    ∫ x in (0 : ℝ)..1, g (x : AddCircle (1 : ℝ))
  have hpi_pos : ∀ N : ℕ, 2 ≤ N → 0 < ((Finset.Icc 2 N).filter Nat.Prime).card := by
    intro N hN
    exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, Nat.prime_two⟩⟩
  have hbasis : ∀ m : ℤ,
      Filter.Tendsto (fun N : ℕ => μ N (@fourier 1 m))
        Filter.atTop (nhds (I (@fourier 1 m))) := by
    intro m
    dsimp only [μ, I]
    rw [integral_fourier_one m]
    by_cases hm : m = 0
    · subst hm
      simp only [ite_true, fourier_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with N hN
      have hne : ((((Finset.Icc 2 N).filter Nat.Prime).card : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (hpi_pos N hN).ne')
      exact (div_self hne).symm
    · simp only [hm, ite_false]
      have hraw := unweighted_weyl_sum_tendsto_zero hα hm
      have hmul := hraw.const_mul (ePhase (-(m : ℝ) * s))
      rw [mul_zero] at hmul
      refine hmul.congr fun N => ?_
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [fourier_coe_apply, ← ePhase_add]
      unfold ePhase
      congr 1
      simp only [Complex.ofReal_one, div_one]
      push_cast
      ring
  have hspan : ∀ P ∈ Submodule.span ℂ (Set.range (@fourier 1)),
      Filter.Tendsto (fun N : ℕ => μ N P) Filter.atTop (nhds (I P)) := by
    intro P hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨m, rfl⟩
      exact hbasis m
    · have h0 : ∀ N : ℕ, μ N 0 = 0 := fun N => by simp [μ]
      have hI0 : I 0 = 0 := by simp [I]
      simp only [h0, hI0]
      exact tendsto_const_nhds
    · intro x y _ _ hx hy
      have hadd : ∀ N : ℕ, μ N (x + y) = μ N x + μ N y := fun N => by
        dsimp only [μ]
        simp only [ContinuousMap.add_apply, Finset.sum_add_distrib, add_div]
      have hIadd : I (x + y) = I x + I y := by
        dsimp only [I]
        have hxI : IntervalIntegrable (fun t : ℝ => x (t : AddCircle (1 : ℝ))) volume 0 1 :=
          (x.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
        have hyI : IntervalIntegrable (fun t : ℝ => y (t : AddCircle (1 : ℝ))) volume 0 1 :=
          (y.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
        exact intervalIntegral.integral_add hxI hyI
      simp only [hadd, hIadd]
      exact hx.add hy
    · intro c x _ hx
      have hsmul : ∀ N : ℕ, μ N (c • x) = c * μ N x := fun N => by
        dsimp only [μ]
        simp only [ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
      have hIsmul : I (c • x) = c * I x := by
        dsimp only [I]
        simp only [ContinuousMap.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
      simp only [hsmul, hIsmul]
      exact hx.const_mul c
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hf_mem : f ∈ (Submodule.span ℂ (Set.range (@fourier 1))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]
    trivial
  have hf_cl : f ∈ closure (Submodule.span ℂ (Set.range (@fourier 1)) : Set C(AddCircle (1 : ℝ), ℂ)) :=
    hf_mem
  rw [Metric.mem_closure_iff] at hf_cl
  obtain ⟨P, hP_span, hdist_fP⟩ := hf_cl (ε / 3) (by linarith)
  have hpt : ∀ z : AddCircle (1 : ℝ), ‖f z - P z‖ < ε / 3 := by
    intro z
    have hle : dist (f z) (P z) ≤ dist f P := ContinuousMap.dist_apply_le_dist z
    rw [dist_eq_norm] at hle
    exact hle.trans_lt hdist_fP
  have hP_lim := Metric.tendsto_atTop.mp (hspan P hP_span) (ε / 3) (by linarith)
  obtain ⟨N₀, hN₀⟩ := hP_lim
  refine ⟨max N₀ 2, fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hμ_diff : ‖μ N f - μ N P‖ ≤ ε / 3 := by
    dsimp only [μ]
    rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _)]
    have hcard_pos : (0 : ℝ) < (((Finset.Icc 2 N).filter Nat.Prime).card : ℝ) :=
      Nat.cast_pos.mpr (hpi_pos N hN2)
    rw [div_le_iff₀ hcard_pos]
    calc ‖∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
            (f (((α * (p : ℝ) - s : ℝ) : AddCircle (1 : ℝ))) -
              P (((α * (p : ℝ) - s : ℝ) : AddCircle (1 : ℝ))))‖
        ≤ ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
            ‖f (((α * (p : ℝ) - s : ℝ) : AddCircle (1 : ℝ))) -
              P (((α * (p : ℝ) - s : ℝ) : AddCircle (1 : ℝ)))‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ (Finset.Icc 2 N).filter Nat.Prime, (ε / 3) :=
          Finset.sum_le_sum fun p _ => (hpt _).le
      _ = (ε / 3) * (((Finset.Icc 2 N).filter Nat.Prime).card : ℝ) := by simp [mul_comm]
  have hI_diff : ‖I f - I P‖ ≤ ε / 3 := by
    dsimp [I]
    have hfI : IntervalIntegrable (fun t : ℝ => f (t : AddCircle (1 : ℝ))) volume 0 1 :=
      (f.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
    have hPI : IntervalIntegrable (fun t : ℝ => P (t : AddCircle (1 : ℝ))) volume 0 1 :=
      (P.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hfI hPI]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := ε / 3) (f := fun t : ℝ => f (t : AddCircle (1 : ℝ)) - P (t : AddCircle (1 : ℝ)))
      (fun t _ => (hpt _).le)
    simpa using hbd
  have hP_close : ‖μ N P - I P‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN₀ N hN0
  rw [dist_eq_norm]
  have hsplit : μ N f - I f = (μ N f - μ N P) + (μ N P - I P) + (I P - I f) := by ring
  rw [hsplit]
  have h1 : ‖(μ N f - μ N P) + (μ N P - I P) + (I P - I f)‖ ≤
      ‖μ N f - μ N P‖ + ‖μ N P - I P‖ + ‖I P - I f‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_sub_rev (I P) (I f)] at h1
  linarith

private noncomputable def trap (a b δ x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x - (a - δ)) / δ) (((b + δ) - x) / δ)))

private lemma trap_continuous (a b δ : ℝ) : Continuous (trap a b δ) := by
  unfold trap
  refine continuous_const.max (continuous_const.min (Continuous.min ?_ ?_))
  · exact (continuous_id.sub continuous_const).div_const δ
  · exact (continuous_const.sub continuous_id).div_const δ

private lemma trap_nonneg (a b δ x : ℝ) : 0 ≤ trap a b δ x := le_max_left _ _

private lemma trap_le_one (a b δ x : ℝ) : trap a b δ x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma trap_eq_zero_of_le {a b δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ a - δ) :
    trap a b δ x = 0 := by
  unfold trap
  have h1 : (x - (a - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have h2 : min 1 (min ((x - (a - δ)) / δ) (((b + δ) - x) / δ)) ≤ 0 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans h1)
  exact max_eq_left h2

private lemma trap_eq_zero_of_ge {a b δ x : ℝ} (hδ : 0 < δ) (hx : b + δ ≤ x) :
    trap a b δ x = 0 := by
  unfold trap
  have h1 : ((b + δ) - x) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have h2 : min 1 (min ((x - (a - δ)) / δ) (((b + δ) - x) / δ)) ≤ 0 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans h1)
  exact max_eq_left h2

private lemma trap_eq_one {a b δ x : ℝ} (hδ : 0 < δ) (hxa : a ≤ x) (hxb : x ≤ b) :
    trap a b δ x = 1 := by
  unfold trap
  have h1 : 1 ≤ (x - (a - δ)) / δ := (one_le_div hδ).mpr (by linarith)
  have h2 : 1 ≤ ((b + δ) - x) / δ := (one_le_div hδ).mpr (by linarith)
  have h3 : min 1 (min ((x - (a - δ)) / δ) (((b + δ) - x) / δ)) = 1 :=
    min_eq_left (le_min h1 h2)
  rw [h3]
  norm_num

private lemma trap_eq_left_ramp {a b δ x : ℝ} (hδ : 0 < δ) (hab : a ≤ b)
    (hx1 : a - δ ≤ x) (hx2 : x ≤ a) :
    trap a b δ x = (x - (a - δ)) / δ := by
  unfold trap
  have h0 : 0 ≤ (x - (a - δ)) / δ := div_nonneg (by linarith) hδ.le
  have h1 : (x - (a - δ)) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith)
  have h2 : 1 ≤ ((b + δ) - x) / δ := (one_le_div hδ).mpr (by linarith)
  rw [min_eq_left (h1.trans h2), min_eq_right h1, max_eq_right h0]

private lemma trap_eq_right_ramp {a b δ x : ℝ} (hδ : 0 < δ) (hab : a ≤ b)
    (hx1 : b ≤ x) (hx2 : x ≤ b + δ) :
    trap a b δ x = ((b + δ) - x) / δ := by
  unfold trap
  have h0 : 0 ≤ ((b + δ) - x) / δ := div_nonneg (by linarith) hδ.le
  have h1 : ((b + δ) - x) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith)
  have h2 : 1 ≤ (x - (a - δ)) / δ := (one_le_div hδ).mpr (by linarith)
  rw [min_eq_right (h1.trans h2), min_eq_right h1, max_eq_right h0]

private lemma integral_trap {a b δ : ℝ} (hδ : 0 < δ) (hab : a ≤ b)
    (h0 : 0 ≤ a - δ) (h1 : b + δ ≤ 1) :
    ∫ x in (0 : ℝ)..1, trap a b δ x = (b - a) + δ := by
  have hint : ∀ r s : ℝ, IntervalIntegrable (trap a b δ) volume r s := fun r s =>
    (trap_continuous a b δ).intervalIntegrable r s
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals (hint 0 (a - δ)) (hint (a - δ) 1)
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hint (a - δ) a) (hint a 1)
  have hsp3 := intervalIntegral.integral_add_adjacent_intervals (hint a b) (hint b 1)
  have hsp4 := intervalIntegral.integral_add_adjacent_intervals (hint b (b + δ)) (hint (b + δ) 1)
  have hI1 : ∫ x in (0 : ℝ)..(a - δ), trap a b δ x = 0 := by
    have heq : ∫ x in (0 : ℝ)..(a - δ), trap a b δ x = ∫ _x in (0 : ℝ)..(a - δ), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le h0] at hx
      exact trap_eq_zero_of_le hδ hx.2
    rw [heq]; simp
  have hI2 : ∫ x in (a - δ)..a, trap a b δ x = δ / 2 := by
    have heq : ∫ x in (a - δ)..a, trap a b δ x = ∫ x in (a - δ)..a, (x - (a - δ)) / δ := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith : a - δ ≤ a)] at hx
      exact trap_eq_left_ramp hδ hab hx.1 hx.2
    rw [heq, intervalIntegral.integral_div,
      intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := fun _ : ℝ => a - δ)
        (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hδ.ne']
    ring
  have hI3 : ∫ x in a..b, trap a b δ x = b - a := by
    have heq : ∫ x in a..b, trap a b δ x = ∫ _x in a..b, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hab] at hx
      exact trap_eq_one hδ hx.1 hx.2
    rw [heq]
    simp
  have hI4 : ∫ x in b..(b + δ), trap a b δ x = δ / 2 := by
    have heq : ∫ x in b..(b + δ), trap a b δ x = ∫ x in b..(b + δ), ((b + δ) - x) / δ := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith : b ≤ b + δ)] at hx
      exact trap_eq_right_ramp hδ hab hx.1 hx.2
    rw [heq, intervalIntegral.integral_div,
      intervalIntegral.integral_sub (f := fun _ : ℝ => b + δ) (g := fun x : ℝ => x)
        (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hδ.ne']
    ring
  have hI5 : ∫ x in (b + δ)..1, trap a b δ x = 0 := by
    have heq : ∫ x in (b + δ)..1, trap a b δ x = ∫ _x in (b + δ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le h1] at hx
      exact trap_eq_zero_of_ge hδ hx.1
    rw [heq]; simp
  linarith

private lemma weyl_trap_tendsto {α : ℝ} (hα : Irrational α) (s a b δ : ℝ)
    (hδ : 0 < δ) (hab : a ≤ b) (h0 : 0 ≤ a - δ) (h1 : b + δ ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, trap a b δ (Int.fract (α * (p : ℝ) - s))) /
          (((Finset.Icc 2 N).filter Nat.Prime).card : ℝ))
      Filter.atTop (nhds ((b - a) + δ)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have h01 : (trap a b δ 0 : ℂ) = (trap a b δ 1 : ℂ) := by
    rw [trap_eq_zero_of_le hδ h0, trap_eq_zero_of_ge hδ h1]
  have hcont_lift : Continuous (AddCircle.liftIco (1 : ℝ) 0 (fun x => (trap a b δ x : ℂ))) :=
    AddCircle.liftIco_zero_continuous h01
      ((Complex.continuous_ofReal.comp (trap_continuous a b δ)).continuousOn)
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨_, hcont_lift⟩
  have hF_eval : ∀ x : ℝ, F (x : AddCircle (1 : ℝ)) = (trap a b δ (Int.fract x) : ℂ) := by
    intro x
    have hcoe : (x : AddCircle (1 : ℝ)) = ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) := by
      rw [QuotientAddGroup.eq]
      change -x + Int.fract x ∈ AddSubgroup.zmultiples (1 : ℝ)
      refine ⟨-⌊x⌋, ?_⟩
      simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.fract]
      ring
    rw [hcoe]
    exact AddCircle.liftIco_zero_coe_apply (f := fun y : ℝ => (trap a b δ y : ℂ))
      ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hF_int : ∫ x in (0 : ℝ)..1, F (x : AddCircle (1 : ℝ)) = (((b - a) + δ : ℝ) : ℂ) := by
    have hne1 : ∀ᵐ x : ℝ ∂volume, x ≠ (1 : ℝ) := by
      rw [ae_iff]
      simp
    have heq : ∫ x in (0 : ℝ)..1, F (x : AddCircle (1 : ℝ)) =
        ∫ x in (0 : ℝ)..1, (trap a b δ x : ℂ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne1] with x hx hxmem
      rw [Set.uIoc_of_le zero_le_one] at hxmem
      have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hxmem.1.le, lt_of_le_of_ne hxmem.2 hx⟩
      exact AddCircle.liftIco_zero_coe_apply (f := fun y : ℝ => (trap a b δ y : ℂ)) hxIco
    rw [heq, intervalIntegral.integral_ofReal, integral_trap hδ hab h0 h1]
  have hlimC := weyl_continuous_tendsto hα s F
  rw [hF_int] at hlimC
  have hlimR := (Complex.continuous_re.tendsto _).comp hlimC
  simpa only [Complex.ofReal_re] using hlimR.congr fun N => by
    simp only [Function.comp_apply, hF_eval, ← Complex.ofReal_sum, ← Complex.ofReal_div,
      Complex.ofReal_re]

private lemma shifted_interval_iff {u v x : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hL1 : v - u < 1) (hx0 : 0 < x) (hx1 : x < 1) :
    (u ≤ x ∧ x ≤ v) ↔
      (1 / 2 - (v - u) / 2 ≤ Int.fract (x - ((u + v) / 2 - 1 / 2)) ∧
        Int.fract (x - ((u + v) / 2 - 1 / 2)) ≤ 1 / 2 + (v - u) / 2) := by
  set s : ℝ := (u + v) / 2 - 1 / 2
  set L : ℝ := v - u
  have hu_eq : u - s = 1 / 2 - L / 2 := by dsimp [s, L]; ring
  have hv_eq : v - s = 1 / 2 + L / 2 := by dsimp [s, L]; ring
  have hlo : 0 < 1 / 2 - L / 2 := by dsimp [L]; linarith
  have hhi : 1 / 2 + L / 2 < 1 := by dsimp [L]; linarith
  constructor
  · rintro ⟨hux, hxv⟩
    have h0 : 0 ≤ x - s := by linarith
    have h1 : x - s < 1 := by linarith
    rw [Int.fract_eq_self.mpr ⟨h0, h1⟩]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    by_contra hnot
    have hcase : x < u ∨ v < x := by
      by_cases h : u ≤ x
      · exact Or.inr (lt_of_not_ge fun hxv => hnot ⟨h, hxv⟩)
      · exact Or.inl (lt_of_not_ge h)
    rcases hcase with hxu | hvx
    · by_cases hxs : 0 ≤ x - s
      · have hxs1 : x - s < 1 := by linarith
        rw [Int.fract_eq_self.mpr ⟨hxs, hxs1⟩] at h1
        linarith
      · push Not at hxs
        have hxs_low : -1 ≤ x - s := by dsimp [s]; linarith
        have hfl : ⌊x - s⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
        have hfr : Int.fract (x - s) = x - s + 1 := by rw [Int.fract, hfl]; push_cast; ring
        rw [hfr] at h2
        dsimp [s, L] at h2
        linarith
    · by_cases hxs : x - s < 1
      · have hxs0 : 0 ≤ x - s := by linarith
        rw [Int.fract_eq_self.mpr ⟨hxs0, hxs⟩] at h2
        linarith
      · push Not at hxs
        have hxs_hi : x - s < 2 := by dsimp [s]; linarith
        have hfl : ⌊x - s⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
        have hfr : Int.fract (x - s) = x - s - 1 := by rw [Int.fract, hfl]; push_cast; ring
        rw [hfr] at h1
        dsimp [s, L] at h1
        linarith

private lemma fract_sub_eq_fract_fract_sub (x s : ℝ) :
    Int.fract (Int.fract x - s) = Int.fract (x - s) := by
  have h : x - s = (Int.fract x - s) + (⌊x⌋ : ℝ) := by rw [Int.fract]; ring
  rw [h, Int.fract_add_intCast]

private lemma prime_fract_pos {α : ℝ} (hα : Irrational α) {p : ℕ} (hp : p.Prime) :
    0 < Int.fract (α * (p : ℝ)) := by
  refine lt_of_le_of_ne (Int.fract_nonneg _) ?_
  intro h0
  have hint : ∃ z : ℤ, α * (p : ℝ) = (z : ℝ) :=
    ⟨⌊α * (p : ℝ)⌋, by linarith [Int.fract_add_floor (α * (p : ℝ))]⟩
  rcases hint with ⟨z, hz⟩
  apply hα
  refine ⟨(z : ℚ) / (p : ℚ), ?_⟩
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  exact (div_eq_iff hpR).mpr hz.symm

theorem vinogradov_main :
    ∀ α : ℝ, Irrational α →
      ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        Filter.Tendsto
          (fun N : ℕ =>
            ((((Finset.Icc 2 N).filter (fun p : ℕ =>
              Nat.Prime p ∧ u ≤ Int.fract (α * (p : ℝ)) ∧
                Int.fract (α * (p : ℝ)) ≤ v)).card : ℝ) /
              (((Finset.Icc 2 N).filter Nat.Prime).card : ℝ)))
          Filter.atTop (nhds (v - u)) := by
  intro α hα u v hu huv hv
  let A : ℕ → Finset ℕ := fun N =>
    (Finset.Icc 2 N).filter (fun p : ℕ =>
      Nat.Prime p ∧ u ≤ Int.fract (α * (p : ℝ)) ∧ Int.fract (α * (p : ℝ)) ≤ v)
  let P : ℕ → Finset ℕ := fun N => (Finset.Icc 2 N).filter Nat.Prime
  have hP_pos : ∀ N : ℕ, 2 ≤ N → (0 : ℝ) < ((P N).card : ℝ) := by
    intro N hN
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr
      ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, Nat.prime_two⟩⟩)
  by_cases heq_uv : u = v
  · subst heq_uv
    rw [sub_self]
    have hcard_le1 : ∀ N : ℕ, (A N).card ≤ 1 := by
      intro N
      refine Finset.card_le_one.mpr ?_
      intro p₁ hp₁ p₂ hp₂
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hfr1 : Int.fract (α * (p₁ : ℝ)) = u := le_antisymm h1.2.2 h1.2.1
      have hfr2 : Int.fract (α * (p₂ : ℝ)) = u := le_antisymm h2.2.2 h2.2.1
      by_contra hne
      have hdiff :
          α * ((((p₁ : ℤ) - (p₂ : ℤ) : ℤ)) : ℝ) =
            ((⌊α * (p₁ : ℝ)⌋ - ⌊α * (p₂ : ℝ)⌋ : ℤ) : ℝ) := by
        have e1 := Int.fract_add_floor (α * (p₁ : ℝ))
        have e2 := Int.fract_add_floor (α * (p₂ : ℝ))
        push_cast
        linarith
      apply hα
      refine ⟨((⌊α * (p₁ : ℝ)⌋ - ⌊α * (p₂ : ℝ)⌋ : ℤ) : ℚ) / (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℚ), ?_⟩
      have hne_z : ((p₁ : ℤ) - (p₂ : ℤ)) ≠ 0 := by
        intro hz
        apply hne
        exact Nat.cast_injective (R := ℤ) (sub_eq_zero.mp hz)
      have hden : ((((p₁ : ℤ) - (p₂ : ℤ) : ℤ)) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne_z
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
      exact (div_eq_iff hden).mpr hdiff.symm
    have hpi_atTop : Filter.Tendsto (fun N : ℕ => ((P N).card : ℝ)) Filter.atTop Filter.atTop := by
      have hdiv : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) * (N : ℝ) / Real.log (N : ℝ))
          Filter.atTop Filter.atTop := by
        have h0 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
          simpa only [Function.comp_def, Real.rpow_one] using
            ((isLittleO_log_rpow_rpow_atTop (1 : ℝ) zero_lt_one).tendsto_div_nhds_zero.comp
              (tendsto_natCast_atTop_atTop (R := ℝ)))
        have hpos : ∀ᶠ N : ℕ in Filter.atTop, 0 < Real.log (N : ℝ) / (N : ℝ) := by
          filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with N hN
          exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < N)))
            (by exact_mod_cast (by omega : 0 < N))
        have hinv : Filter.Tendsto (fun N : ℕ => (N : ℝ) / Real.log (N : ℝ))
            Filter.atTop Filter.atTop := by
          have := Filter.Tendsto.inv_tendsto_nhdsGT_zero
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 hpos)
          refine this.congr fun N => by simp [inv_div]
        have hmul := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hinv
        refine hmul.congr fun N => by ring
      exact Filter.tendsto_atTop_mono' Filter.atTop prime_card_lower_eventually hdiv
    have hinv0 : Filter.Tendsto (fun N : ℕ => (((P N).card : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hpi_atTop
    refine squeeze_zero' (Filter.Eventually.of_forall fun N => by positivity) ?_ hinv0
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with N _hN
    have hle1 : ((A N).card : ℝ) ≤ 1 := by exact_mod_cast hcard_le1 N
    rw [div_eq_mul_inv]
    simpa [one_mul] using mul_le_mul_of_nonneg_right hle1 (inv_nonneg.mpr (Nat.cast_nonneg _))
  have huv_lt : u < v := lt_of_le_of_ne huv heq_uv
  by_cases hfull : v - u = 1
  · have hu0 : u = 0 := by linarith
    have hv1 : v = 1 := by linarith
    rw [hfull]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with N hN
    have hAP : A N = P N := by
      ext p
      simp only [A, P, Finset.mem_filter, hu0, hv1]
      constructor
      · rintro ⟨hpIcc, hp, _, _⟩; exact ⟨hpIcc, hp⟩
      · rintro ⟨hpIcc, hp⟩
        exact ⟨hpIcc, hp, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    change 1 = ((A N).card : ℝ) / ((P N).card : ℝ)
    rw [hAP, div_self (hP_pos N hN).ne']
  have hL1 : v - u < 1 := lt_of_le_of_ne (by linarith) hfull
  set L : ℝ := v - u
  set s : ℝ := (u + v) / 2 - 1 / 2
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have h1L_pos : 0 < 1 - L := by dsimp [L]; linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (ε / 2) (min (L / 4) ((1 - L) / 4))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδ_eps : δ ≤ ε / 2 := min_le_left _ _
  have hδ_L : δ ≤ L / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_1L : δ ≤ (1 - L) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hhi_lim := weyl_trap_tendsto hα s
    (1 / 2 - L / 2) (1 / 2 + L / 2) δ hδ_pos (by linarith) (by linarith) (by linarith)
  have hlo_lim := weyl_trap_tendsto hα s
    (1 / 2 - L / 2 + δ) (1 / 2 + L / 2 - δ) δ hδ_pos (by linarith) (by linarith) (by linarith)
  have hhi_ev : ∀ᶠ N : ℕ in Filter.atTop,
      (∑ p ∈ P N, trap (1 / 2 - L / 2) (1 / 2 + L / 2) δ
        (Int.fract (α * (p : ℝ) - s))) / ((P N).card : ℝ) < L + ε := by
    have hgt : ((1 / 2 + L / 2) - (1 / 2 - L / 2)) + δ < L + ε := by linarith
    exact hhi_lim.eventually (gt_mem_nhds hgt)
  have hlo_ev : ∀ᶠ N : ℕ in Filter.atTop,
      L - ε <
      (∑ p ∈ P N, trap (1 / 2 - L / 2 + δ) (1 / 2 + L / 2 - δ) δ
        (Int.fract (α * (p : ℝ) - s))) / ((P N).card : ℝ) := by
    have hlt : L - ε < ((1 / 2 + L / 2 - δ) - (1 / 2 - L / 2 + δ)) + δ := by linarith
    exact hlo_lim.eventually (lt_mem_nhds hlt)
  have hall : ∀ᶠ N : ℕ in Filter.atTop, dist (((A N).card : ℝ) / ((P N).card : ℝ)) L < ε := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), hhi_ev, hlo_ev] with N hN hhi hlo
    have hA_eq : ((A N).card : ℝ) =
        ∑ p ∈ P N, if u ≤ Int.fract (α * (p : ℝ)) ∧ Int.fract (α * (p : ℝ)) ≤ v then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
      have hset : A N = (P N).filter
          (fun p : ℕ => u ≤ Int.fract (α * (p : ℝ)) ∧ Int.fract (α * (p : ℝ)) ≤ v) := by
        ext p
        simp only [A, P, Finset.mem_filter]
        tauto
      rw [hset]
    have hupper : ((A N).card : ℝ) ≤
        ∑ p ∈ P N, trap (1 / 2 - L / 2) (1 / 2 + L / 2) δ
          (Int.fract (α * (p : ℝ) - s)) := by
      rw [hA_eq]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hx0 : 0 < Int.fract (α * (p : ℝ)) := prime_fract_pos hα hp_prime
      have hx1 : Int.fract (α * (p : ℝ)) < 1 := Int.fract_lt_one _
      by_cases hmem : u ≤ Int.fract (α * (p : ℝ)) ∧ Int.fract (α * (p : ℝ)) ≤ v
      · simp only [hmem, and_self, ite_true]
        have hsh := (shifted_interval_iff hu huv_lt hv hL1 hx0 hx1).mp hmem
        rw [fract_sub_eq_fract_fract_sub] at hsh
        rw [trap_eq_one hδ_pos hsh.1 hsh.2]
      · simp only [hmem, ite_false]
        exact trap_nonneg _ _ _ _
    have hlower :
        ∑ p ∈ P N, trap (1 / 2 - L / 2 + δ) (1 / 2 + L / 2 - δ) δ (Int.fract (α * (p : ℝ) - s)) ≤
        ((A N).card : ℝ) := by
      rw [hA_eq]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hx0 : 0 < Int.fract (α * (p : ℝ)) := prime_fract_pos hα hp_prime
      have hx1 : Int.fract (α * (p : ℝ)) < 1 := Int.fract_lt_one _
      by_cases hmem : u ≤ Int.fract (α * (p : ℝ)) ∧ Int.fract (α * (p : ℝ)) ≤ v
      · simp only [hmem, and_self, ite_true]
        exact trap_le_one _ _ _ _
      · simp only [hmem, ite_false]
        have hnotsh : ¬ (1 / 2 - L / 2 ≤ Int.fract (α * (p : ℝ) - s) ∧
            Int.fract (α * (p : ℝ) - s) ≤ 1 / 2 + L / 2) := by
          intro hsh
          apply hmem
          rw [← fract_sub_eq_fract_fract_sub] at hsh
          exact (shifted_interval_iff hu huv_lt hv hL1 hx0 hx1).mpr hsh
        by_cases hle : Int.fract (α * (p : ℝ) - s) ≤ 1 / 2 - L / 2
        · have h0 := trap_eq_zero_of_le
            (a := 1 / 2 - L / 2 + δ) (b := 1 / 2 + L / 2 - δ)
            (x := Int.fract (α * (p : ℝ) - s)) hδ_pos (by linarith)
          rw [h0]
        · have hge : 1 / 2 + L / 2 ≤ Int.fract (α * (p : ℝ) - s) := by
            push Not at hle
            by_contra hlt
            push Not at hlt
            exact hnotsh ⟨hle.le, hlt.le⟩
          have h0 := trap_eq_zero_of_ge
            (a := 1 / 2 - L / 2 + δ) (b := 1 / 2 + L / 2 - δ)
            (x := Int.fract (α * (p : ℝ) - s)) hδ_pos (by linarith)
          rw [h0]
    have hP_pos_N : (0 : ℝ) < ((P N).card : ℝ) := hP_pos N hN
    have hup_div : ((A N).card : ℝ) / ((P N).card : ℝ) < L + ε :=
      (div_le_div_of_nonneg_right hupper hP_pos_N.le).trans_lt hhi
    have hlo_div : L - ε < ((A N).card : ℝ) / ((P N).card : ℝ) :=
      hlo.trans_le (div_le_div_of_nonneg_right hlower hP_pos_N.le)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  exact Filter.eventually_atTop.mp hall

end Conjectures.Goldbach.Vinogradov1947Aux

theorem Conjectures.Goldbach.Vinogradov1947AlphaPEquidistributionModOne : (letI := Classical.propDecidable;
∀ α : ℝ, Irrational α →
  ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
    Filter.Tendsto
      (fun N : ℕ =>
        ((((Finset.Icc 2 N).filter (fun p : ℕ =>
          Nat.Prime p ∧ u ≤ Int.fract (α * (p : ℝ)) ∧
            Int.fract (α * (p : ℝ)) ≤ v)).card : ℝ) /
          (((Finset.Icc 2 N).filter Nat.Prime).card : ℝ)))
      Filter.atTop (nhds (v - u))) := by
  intro α hα u v hu huv hv
  refine (Conjectures.Goldbach.Vinogradov1947Aux.vinogradov_main α hα u v hu huv hv).congr fun N => ?_
  congr 2
  · congr 1; ext p; simp
  · congr 1; ext p; simp
