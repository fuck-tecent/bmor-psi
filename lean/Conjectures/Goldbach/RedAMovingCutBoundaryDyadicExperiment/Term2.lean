import Mathlib
import Conjectures.Goldbach.RedAMovingCutBoundaryDyadicExperiment.Helper

namespace RedAMovingCut

open Finset ArithmeticFunction

noncomputable section

set_option maxRecDepth 4096 in
/-- Key Möbius-over-totient sum bound on `[a0, k]` when `N^{0.48} < 2^j ≤ a0 ≤ k < 2^{j+1}`. -/
lemma moebius_div_totient_Icc_bound (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N j a0 k : ℕ, 1000 ≤ N →
      N ^ (96 : ℕ) < (2 ^ j) ^ (200 : ℕ) →
      2 ^ j ≤ a0 → a0 ≤ k → k < 2 ^ (j + 1) → k < N →
      |∑ q ∈ (Finset.Icc a0 k).filter (fun q => Nat.Coprime q N),
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)| ≤
        C * (N : ℝ) ^ (-(4 / 100 : ℝ)) := by
  obtain ⟨Cmu, hCmu, hmu⟩ := moebius_coprime_Icc_bound hGRH
  -- Bound log N ≤ C_log * N^{1/100} for all N ≥ 1000
  have hlog_pow : ∀ N : ℕ, 1000 ≤ N → Real.log (N : ℝ) ≤ 100 * (N : ℝ) ^ (1 / 100 : ℝ) := by
    intro N hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN0 (1 / 100 : ℝ))
    rw [Real.log_rpow hN0] at h1
    linarith
  refine ⟨16 * Cmu + 2000, by positivity, fun N j a0 k hN h2j_lo ha0 hk hk_hi hkN => ?_⟩
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have h2j_pos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
  have ha0_pos : 1 ≤ a0 := h2j_pos.trans ha0
  have hk_pos : 1 ≤ k := ha0_pos.trans hk
  have h2j_gt : (N : ℝ) ^ (48 / 100 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by
    have hcast : ((N ^ (96 : ℕ) : ℕ) : ℝ) < (((2 ^ j) ^ (200 : ℕ) : ℕ) : ℝ) :=
      Nat.cast_lt.mpr h2j_lo
    rw [Nat.cast_pow (m := N), Nat.cast_pow (m := 2 ^ j)] at hcast
    have h2 : (N : ℝ) ^ ((96 : ℕ) : ℝ) < ((2 ^ j : ℕ) : ℝ) ^ ((200 : ℕ) : ℝ) := by
      rwa [Real.rpow_natCast, Real.rpow_natCast]
    have h3 := Real.rpow_lt_rpow (Real.rpow_nonneg hN0.le _) h2 (show (0 : ℝ) < 1 / 200 by norm_num)
    rw [← Real.rpow_mul hN0.le, ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((96 : ℕ) : ℝ) * (1 / 200 : ℝ) = (48 / 100 : ℝ) by norm_num,
      show ((200 : ℕ) : ℝ) * (1 / 200 : ℝ) = 1 by norm_num, Real.rpow_one] at h3
    exact h3
  have ha0_gt : (N : ℝ) ^ (48 / 100 : ℝ) < (a0 : ℝ) :=
    h2j_gt.trans_le (by exact_mod_cast ha0)
  -- Expand 1 / φ(q) = ∑_{a ∣ q} 1 / (q * φ(a)) for squarefree q, then rewrite q = a * b
  have hexpand :
      (∑ q ∈ (Finset.Icc a0 k).filter (fun q => Nat.Coprime q N),
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) =
      ∑ a ∈ (Finset.Icc 1 k).filter (fun a => Nat.Coprime a N),
        (((ArithmeticFunction.moebius a : ℤ) : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) *
          (∑ b ∈ Finset.Icc ((a0 + a - 1) / a) (k / a),
            if Nat.Coprime b (a * N) then ((ArithmeticFunction.moebius b : ℤ) : ℝ) / (b : ℝ) else 0) := by
    have hstep1 :
        (∑ q ∈ (Finset.Icc a0 k).filter (fun q => Nat.Coprime q N),
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) =
        ∑ q ∈ (Finset.Icc a0 k).filter (fun q => Nat.Coprime q N),
          ∑ a ∈ Finset.Icc 1 k,
            if a ∣ q ∧ Nat.Coprime a N then
              ((ArithmeticFunction.moebius q : ℤ) : ℝ) / ((q : ℝ) * (Nat.totient a : ℝ))
            else 0 := by
      refine Finset.sum_congr rfl fun q hq => ?_
      obtain ⟨hqI, hqN⟩ := Finset.mem_filter.mp hq
      have hq_lo := (Finset.mem_Icc.mp hqI).1
      have hq_hi := (Finset.mem_Icc.mp hqI).2
      have hq1 : 1 ≤ q := ha0_pos.trans hq_lo
      by_cases hsq : Squarefree q
      · have hinv := squarefree_inv_totient_eq_sum q hsq
        rw [div_eq_mul_inv, ← one_div, hinv, Finset.mul_sum, ← Finset.sum_filter]
        have hfilt : (Finset.Icc 1 k).filter (fun a => a ∣ q ∧ Nat.Coprime a N) = q.divisors := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
          constructor
          · rintro ⟨_, haq, _⟩; exact ⟨haq, by omega⟩
          · rintro ⟨haq, _⟩
            have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos haq (by omega)
            exact ⟨⟨ha1, (Nat.le_of_dvd (by omega) haq).trans hq_hi⟩, haq,
              Nat.Coprime.coprime_dvd_left haq hqN⟩
        rw [hfilt]
        refine Finset.sum_congr rfl fun a _ => by ring
      · have hmu0 : ArithmeticFunction.moebius q = 0 :=
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
        simp [hmu0]
    rw [hstep1, Finset.sum_comm]
    -- Fix outer sum to a ∈ (Icc 1 k).filter (Coprime · N)
    have houter :
        (∑ a ∈ Finset.Icc 1 k, ∑ q ∈ (Finset.Icc a0 k).filter (fun q => Nat.Coprime q N),
          if a ∣ q ∧ Nat.Coprime a N then
            ((ArithmeticFunction.moebius q : ℤ) : ℝ) / ((q : ℝ) * (Nat.totient a : ℝ))
          else 0) =
        ∑ a ∈ (Finset.Icc 1 k).filter (fun a => Nat.Coprime a N),
          ∑ q ∈ (Finset.Icc a0 k).filter (fun q => Nat.Coprime q N ∧ a ∣ q),
            ((ArithmeticFunction.moebius q : ℤ) : ℝ) / ((q : ℝ) * (Nat.totient a : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases haN : Nat.Coprime a N
      · rw [if_pos haN, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext q; simp only [Finset.mem_filter]; tauto
      · rw [if_neg haN]
        refine Finset.sum_eq_zero fun q _ => ?_
        simp [haN]
    rw [Finset.sum_filter] at houter ⊢
    rw [houter]
    refine Finset.sum_congr rfl fun a ha => ?_
    by_cases haN : Nat.Coprime a N
    · rw [if_pos haN, if_pos haN]
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      -- Reindex q = a * b
      rw [Finset.mul_sum]
      have hbij :
          (∑ q ∈ (Finset.Icc a0 k).filter (fun q => Nat.Coprime q N ∧ a ∣ q),
            ((ArithmeticFunction.moebius q : ℤ) : ℝ) / ((q : ℝ) * (Nat.totient a : ℝ))) =
          ∑ b ∈ (Finset.Icc ((a0 + a - 1) / a) (k / a)).filter (fun b => Nat.Coprime b N),
            ((ArithmeticFunction.moebius (a * b) : ℤ) : ℝ) / (((a * b : ℕ) : ℝ) * (Nat.totient a : ℝ)) := by
        refine Finset.sum_bij (fun q _ => q / a) ?_ ?_ ?_ ?_
        · intro q hq
          obtain ⟨hqI, hqN, haq⟩ := Finset.mem_filter.mp hq
          obtain ⟨hqa0, hqk⟩ := Finset.mem_Icc.mp hqI
          rcases haq with ⟨b, rfl⟩
          have hb_eq : a * b / a = b := Nat.mul_div_cancel_left b (by omega)
          rw [hb_eq, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨?_, ?_⟩, (Nat.coprime_mul_iff_left.mp hqN).2⟩
          · rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
            omega
          · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hqk)
        · intro q1 hq1 q2 hq2 heq
          have hd1 := (Finset.mem_filter.mp hq1).2.2
          have hd2 := (Finset.mem_filter.mp hq2).2.2
          calc
            q1 = a * (q1 / a) := (Nat.mul_div_cancel' hd1).symm
            _ = a * (q2 / a) := by rw [heq]
            _ = q2 := Nat.mul_div_cancel' hd2
        · intro b hb
          obtain ⟨hbI, hbN⟩ := Finset.mem_filter.mp hb
          obtain ⟨hblo, hbhi⟩ := Finset.mem_Icc.mp hbI
          refine ⟨a * b, ?_, Nat.mul_div_cancel_left b (by omega)⟩
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨?_, ?_⟩, Nat.Coprime.mul_left haN hbN, dvd_mul_right a b⟩
          · have h1 : a0 + a - 1 < a * b + a := by
              have hdiv := Nat.div_le_iff_le_mul_add_pred (show 0 < a by omega) |>.mp hblo
              omega
            omega
          · have h2 := (Nat.le_div_iff_mul_le (show 0 < a by omega)).mp hbhi
            linarith [show b * a = a * b by ring]
        · intro q hq
          have hd := (Finset.mem_filter.mp hq).2.2
          rw [Nat.mul_div_cancel' hd]
      rw [hbij, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hbN : Nat.Coprime b N
      · rw [if_pos hbN]
        by_cases hba : Nat.Coprime b a
        · have hcop_b : Nat.Coprime b (a * N) := Nat.Coprime.mul_right hba hbN
          rw [if_pos hcop_b]
          have hmul : ArithmeticFunction.moebius (a * b) =
              ArithmeticFunction.moebius a * ArithmeticFunction.moebius b :=
            ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hba.symm
          rw [hmul]
          push_cast; ring
        · have hncop_b : ¬ Nat.Coprime b (a * N) := fun h => hba (Nat.coprime_mul_iff_right.mp h).1
          rw [if_neg hncop_b, mul_zero]
          have hnot_sq : ¬ Squarefree (a * b) := by
            intro hsq
            have h1 := (Nat.squarefree_mul_iff.mp hsq).1
            exact hba h1.symm
          have hmu0 : ArithmeticFunction.moebius (a * b) = 0 :=
            ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq
          simp [hmu0]
      · rw [if_neg hbN]
        have hncop_b : ¬ Nat.Coprime b (a * N) := fun h => hbN (Nat.coprime_mul_iff_right.mp h).2
        rw [if_neg hncop_b, mul_zero]
    · rw [if_neg haN, if_neg haN]
  rw [hexpand]
  -- Split a ∈ Icc 1 k into a ≤ Acut and a > Acut, with Acut = floor(N^(1/10))
  let Acut : ℕ := Nat.floor ((N : ℝ) ^ (1 / 10 : ℝ))
  have hAcut_ge1 : 1 ≤ Acut := by
    apply Nat.le_floor
    exact Real.one_le_rpow hN1 (by norm_num)
  have hAcut_le : (Acut : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
  have hAcut_gt : (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) ≤ (Acut : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 10 : ℝ))
    have h2 : (3 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
      have h1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h210 : (3 / 2 : ℝ) ^ ((10 : ℕ) : ℝ) ≤ (N : ℝ) := by
        rw [Real.rpow_natCast]; norm_num; linarith
      have hr := Real.rpow_le_rpow (by positivity) h210 (show (0 : ℝ) ≤ 1 / 10 by norm_num)
      rw [← Real.rpow_mul (by norm_num)] at hr
      norm_num at hr
      exact hr
    dsimp [Acut]; linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsplit :
      (∑ a ∈ (Finset.Icc 1 k).filter (fun a => Nat.Coprime a N),
        |(((ArithmeticFunction.moebius a : ℤ) : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) *
          (∑ b ∈ Finset.Icc ((a0 + a - 1) / a) (k / a),
            if Nat.Coprime b (a * N) then ((ArithmeticFunction.moebius b : ℤ) : ℝ) / (b : ℝ) else 0)|) ≤
      (∑ a ∈ Finset.Icc 1 Acut,
        (1 / ((a : ℝ) * (Nat.totient a : ℝ))) * (4 * Cmu * (N : ℝ) ^ (-(4 / 100 : ℝ)))) +
      (∑ a ∈ Finset.Ioc Acut k,
        (1 / ((a : ℝ) * (Nat.totient a : ℝ))) * (Real.log (N : ℝ) + 1)) := by
    have hpart :
        (Finset.Icc 1 k).filter (fun a => Nat.Coprime a N) ⊆
          Finset.Icc 1 Acut ∪ Finset.Ioc Acut k := by
      intro a ha
      have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 Acut) (Finset.Ioc Acut k) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      have h1 := (Finset.mem_Icc.mp ha1).2
      have h2 := (Finset.mem_Ioc.mp ha2).1
      omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hpart (fun _ _ _ => abs_nonneg _)).trans ?_
    rw [Finset.sum_union hdisj]
    refine add_le_add (Finset.sum_le_sum fun a ha => ?_) (Finset.sum_le_sum fun a ha => ?_)
    · -- Main range: 1 ≤ a ≤ Acut
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have haA : a ≤ Acut := (Finset.mem_Icc.mp ha).2
      have haR_le : (a : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
        (show (a : ℝ) ≤ (Acut : ℝ) by exact_mod_cast haA).trans hAcut_le
      have ha0_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
      rw [abs_mul, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (a : ℝ) * (Nat.totient a : ℝ) by positivity)]
      have hmu_le : |((ArithmeticFunction.moebius a : ℤ) : ℝ)| / ((a : ℝ) * (Nat.totient a : ℝ)) ≤
          1 / ((a : ℝ) * (Nat.totient a : ℝ)) :=
        div_le_div_of_nonneg_right (abs_moebius_real_le_one a) (by positivity)
      let lo := (a0 + a - 1) / a
      let hi := k / a
      have hinner :
          |∑ b ∈ Finset.Icc lo hi,
            if Nat.Coprime b (a * N) then ((ArithmeticFunction.moebius b : ℤ) : ℝ) / (b : ℝ) else 0| ≤
          4 * Cmu * (N : ℝ) ^ (-(4 / 100 : ℝ)) := by
        by_cases hlh : hi < lo
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, abs_zero]
          positivity
        · push_neg at hlh
          have hlo1 : 1 ≤ lo := by
            dsimp [lo]
            exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have ha0_le_alo : a0 ≤ a * lo := by
            have hdiv := Nat.div_add_mod (a0 + a - 1) a
            have hmod := Nat.mod_lt (a0 + a - 1) (show 0 < a by omega)
            dsimp [lo]; omega
          have hlo_ge : (N : ℝ) ^ (38 / 100 : ℝ) ≤ (lo : ℝ) := by
            have h1 : (N : ℝ) ^ (48 / 100 : ℝ) ≤ (a : ℝ) * (lo : ℝ) :=
              ha0_gt.le.trans (by exact_mod_cast ha0_le_alo)
            have h2 : (N : ℝ) ^ (48 / 100 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) * (lo : ℝ) :=
              h1.trans (mul_le_mul_of_nonneg_right haR_le (Nat.cast_nonneg _))
            have hpow : (N : ℝ) ^ (48 / 100 : ℝ) = (N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (38 / 100 : ℝ) := by
              rw [← Real.rpow_add hN0]; norm_num
            rw [hpow] at h2
            exact le_of_mul_le_mul_left h2 (Real.rpow_pos_of_pos hN0 _)
          have hhi_le : hi ≤ 2 * lo := by
            have h1 : a * hi ≤ k := Nat.mul_div_le k a
            have h2 : k < 2 * a0 := by
              have : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
              omega
            have h3 : a * hi ≤ a * (2 * lo) := by nlinarith
            exact Nat.le_of_mul_le_mul_left h3 (by omega)
          have hcongr :
              (∑ b ∈ Finset.Icc lo hi,
                if Nat.Coprime b (a * N) then ((ArithmeticFunction.moebius b : ℤ) : ℝ) / (b : ℝ) else 0) =
              ∑ b ∈ Finset.Icc lo hi,
                (if Nat.Coprime b (a * N) then ((ArithmeticFunction.moebius b : ℤ) : ℝ) else 0) *
                  ((1 : ℝ) / (b : ℝ)) := by
            refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
          rw [hcongr]
          have hM : 0 ≤ Cmu * ((a * N : ℕ) : ℝ) ^ (1 / 100 : ℝ) * (hi : ℝ) ^ (76 / 100 : ℝ) := by
            positivity
          have hF : ∀ u ∈ Finset.Icc lo hi,
              |∑ b ∈ Finset.Icc lo u,
                if Nat.Coprime b (a * N) then ((ArithmeticFunction.moebius b : ℤ) : ℝ) else 0| ≤
              Cmu * ((a * N : ℕ) : ℝ) ^ (1 / 100 : ℝ) * (hi : ℝ) ^ (76 / 100 : ℝ) := by
            intro u hu
            obtain ⟨hlou, huhi⟩ := Finset.mem_Icc.mp hu
            have h1 := hmu (a * N) lo u (Nat.mul_pos ha1 (by omega)) hlo1 hlou
            refine h1.trans ?_
            have hr : (u : ℝ) ^ (76 / 100 : ℝ) ≤ (hi : ℝ) ^ (76 / 100 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast huhi) (by norm_num)
            exact mul_le_mul_of_nonneg_left hr (by positivity)
          have habel := abel_sum_Icc_antitone_nonneg (g := fun b : ℕ => (1 : ℝ) / (b : ℝ)) hlh hM
            (fun b _ => by positivity)
            (fun b hb => by
              have hb1 : 1 ≤ b := hlo1.trans (Finset.mem_Ico.mp hb).1
              have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
              exact one_div_le_one_div_of_le hb0 (by push_cast; linarith))
            hF
          refine habel.trans ?_
          have hlo0 : (0 : ℝ) < (lo : ℝ) := by exact_mod_cast hlo1
          have haN_le : ((a * N : ℕ) : ℝ) ^ (1 / 100 : ℝ) ≤ (N : ℝ) ^ (11 / 1000 : ℝ) := by
            have h1 : ((a * N : ℕ) : ℝ) ≤ (N : ℝ) ^ (11 / 10 : ℝ) := by
              rw [Nat.cast_mul]
              have : (N : ℝ) ^ (11 / 10 : ℝ) = (N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) := by
                rw [show (11 / 10 : ℝ) = 1 / 10 + 1 by norm_num, Real.rpow_add hN0, Real.rpow_one]
              rw [this]
              exact mul_le_mul_of_nonneg_right haR_le hN0.le
            calc
              ((a * N : ℕ) : ℝ) ^ (1 / 100 : ℝ)
                ≤ ((N : ℝ) ^ (11 / 10 : ℝ)) ^ (1 / 100 : ℝ) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by norm_num)
              _ = (N : ℝ) ^ (11 / 1000 : ℝ) := by
                  rw [← Real.rpow_mul hN0.le]; norm_num
          have hhi_pow : (hi : ℝ) ^ (76 / 100 : ℝ) * (1 / (lo : ℝ)) ≤ 2 * (N : ℝ) ^ (-(912 / 10000 : ℝ)) := by
            have h1 : (hi : ℝ) ^ (76 / 100 : ℝ) ≤ (2 * (lo : ℝ)) ^ (76 / 100 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hhi_le) (by norm_num)
            have h2 : (2 * (lo : ℝ)) ^ (76 / 100 : ℝ) = (2 : ℝ) ^ (76 / 100 : ℝ) * (lo : ℝ) ^ (76 / 100 : ℝ) :=
              Real.mul_rpow (by norm_num) hlo0.le
            have h2p : (2 : ℝ) ^ (76 / 100 : ℝ) ≤ 2 := by
              calc (2 : ℝ) ^ (76 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := Real.rpow_one 2
            have hlo_comb : (lo : ℝ) ^ (76 / 100 : ℝ) * (1 / (lo : ℝ)) = (lo : ℝ) ^ (-(24 / 100 : ℝ)) := by
              rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hlo0]; norm_num
            have hlo_dec : (lo : ℝ) ^ (-(24 / 100 : ℝ)) ≤ (N : ℝ) ^ (-(912 / 10000 : ℝ)) := by
              calc
                (lo : ℝ) ^ (-(24 / 100 : ℝ))
                  ≤ ((N : ℝ) ^ (38 / 100 : ℝ)) ^ (-(24 / 100 : ℝ)) :=
                    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hN0 _) hlo_ge (by norm_num)
                _ = (N : ℝ) ^ (-(912 / 10000 : ℝ)) := by
                    rw [← Real.rpow_mul hN0.le]; norm_num
            calc
              (hi : ℝ) ^ (76 / 100 : ℝ) * (1 / (lo : ℝ))
                ≤ (2 * (lo : ℝ) ^ (76 / 100 : ℝ)) * (1 / (lo : ℝ)) := by
                  apply mul_le_mul_of_nonneg_right _ (by positivity)
                  rw [h2] at h1
                  exact h1.trans (mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hlo0.le _))
              _ = 2 * ((lo : ℝ) ^ (76 / 100 : ℝ) * (1 / (lo : ℝ))) := by ring
              _ = 2 * (lo : ℝ) ^ (-(24 / 100 : ℝ)) := by rw [hlo_comb]
              _ ≤ 2 * (N : ℝ) ^ (-(912 / 10000 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hlo_dec (by norm_num)
          have hcomb : (N : ℝ) ^ (11 / 1000 : ℝ) * (N : ℝ) ^ (-(912 / 10000 : ℝ)) ≤
              (N : ℝ) ^ (-(4 / 100 : ℝ)) := by
            rw [← Real.rpow_add hN0]
            exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          calc
            Cmu * ((a * N : ℕ) : ℝ) ^ (1 / 100 : ℝ) * (hi : ℝ) ^ (76 / 100 : ℝ) * (1 / (lo : ℝ))
              = Cmu * (((a * N : ℕ) : ℝ) ^ (1 / 100 : ℝ) * ((hi : ℝ) ^ (76 / 100 : ℝ) * (1 / (lo : ℝ)))) := by
                ring
            _ ≤ Cmu * ((N : ℝ) ^ (11 / 1000 : ℝ) * (2 * (N : ℝ) ^ (-(912 / 10000 : ℝ)))) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact mul_le_mul haN_le hhi_pow (by positivity) (by positivity)
            _ = 2 * Cmu * ((N : ℝ) ^ (11 / 1000 : ℝ) * (N : ℝ) ^ (-(912 / 10000 : ℝ))) := by ring
            _ ≤ 2 * Cmu * (N : ℝ) ^ (-(4 / 100 : ℝ)) :=
                mul_le_mul_of_nonneg_left hcomb (by positivity)
            _ ≤ 4 * Cmu * (N : ℝ) ^ (-(4 / 100 : ℝ)) := by
                have hnn : 0 ≤ Cmu * (N : ℝ) ^ (-(4 / 100 : ℝ)) := by positivity
                linarith
      exact mul_le_mul hmu_le hinner (abs_nonneg _) (by positivity)
    · -- Tail range: Acut < a ≤ k
      have ha1 : 1 ≤ a := by
        have := (Finset.mem_Ioc.mp ha).1; omega
      rw [abs_mul, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (a : ℝ) * (Nat.totient a : ℝ) by positivity)]
      have hmu_le : |((ArithmeticFunction.moebius a : ℤ) : ℝ)| / ((a : ℝ) * (Nat.totient a : ℝ)) ≤
          1 / ((a : ℝ) * (Nat.totient a : ℝ)) :=
        div_le_div_of_nonneg_right (abs_moebius_real_le_one a) (by positivity)
      have hinner :
          |∑ b ∈ Finset.Icc ((a0 + a - 1) / a) (k / a),
            if Nat.Coprime b (a * N) then ((ArithmeticFunction.moebius b : ℤ) : ℝ) / (b : ℝ) else 0| ≤
          Real.log (N : ℝ) + 1 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hlo1 : 1 ≤ (a0 + a - 1) / a :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hhiN : k / a ≤ N := (Nat.div_le_self k a).trans hkN.le
        have hsub : Finset.Icc ((a0 + a - 1) / a) (k / a) ⊆ Finset.Icc 1 N := by
          intro b hb
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hb
          exact Finset.mem_Icc.mpr ⟨hlo1.trans h1, h2.trans hhiN⟩
        calc
          ∑ b ∈ Finset.Icc ((a0 + a - 1) / a) (k / a),
              |if Nat.Coprime b (a * N) then ((ArithmeticFunction.moebius b : ℤ) : ℝ) / (b : ℝ) else 0|
            ≤ ∑ b ∈ Finset.Icc ((a0 + a - 1) / a) (k / a), (1 : ℝ) / (b : ℝ) := by
              refine Finset.sum_le_sum fun b _ => ?_
              split_ifs
              · rw [abs_div, abs_of_nonneg (a := (b : ℝ)) (Nat.cast_nonneg b)]
                exact div_le_div_of_nonneg_right (abs_moebius_real_le_one b) (Nat.cast_nonneg b)
              · rw [abs_zero]; positivity
          _ ≤ ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ ≤ Real.log (N : ℝ) + 1 := sum_inv_Icc_le N (by omega)
      exact mul_le_mul hmu_le hinner (abs_nonneg _) (by positivity)
  refine hsplit.trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have h1 : (∑ a ∈ Finset.Icc 1 Acut, (1 : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) *
      (4 * Cmu * (N : ℝ) ^ (-(4 / 100 : ℝ))) ≤ 16 * Cmu * (N : ℝ) ^ (-(4 / 100 : ℝ)) := by
    have hsum := sum_inv_mul_totient_Icc_le Acut
    have hm := mul_le_mul_of_nonneg_right hsum (show 0 ≤ 4 * Cmu * (N : ℝ) ^ (-(4 / 100 : ℝ)) by positivity)
    linarith
  have h2 : (∑ a ∈ Finset.Ioc Acut k, (1 : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) *
      (Real.log (N : ℝ) + 1) ≤ 2000 * (N : ℝ) ^ (-(4 / 100 : ℝ)) := by
    have hsum := sum_inv_mul_totient_Ioc_le Acut k hAcut_ge1
    have hsqrtA : (1 / Real.sqrt 3) * (N : ℝ) ^ (5 / 100 : ℝ) ≤ Real.sqrt (Acut : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hAcut_gt
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one,
        Real.sqrt_eq_rpow (x := (N : ℝ) ^ (1 / 10 : ℝ)), ← Real.rpow_mul hN0.le,
        show (1 / 10 : ℝ) * (1 / 2 : ℝ) = (5 / 100 : ℝ) by norm_num] at h1
      exact h1
    have hdiv : 2 * Real.sqrt 2 / Real.sqrt (Acut : ℝ) ≤ 5 * (N : ℝ) ^ (-(5 / 100 : ℝ)) := by
      have hpos1 : 0 < (1 / Real.sqrt 3) * (N : ℝ) ^ (5 / 100 : ℝ) := by positivity
      have hpos2 : 0 < Real.sqrt (Acut : ℝ) := lt_of_lt_of_le hpos1 hsqrtA
      calc
        2 * Real.sqrt 2 / Real.sqrt (Acut : ℝ)
          ≤ 2 * Real.sqrt 2 / ((1 / Real.sqrt 3) * (N : ℝ) ^ (5 / 100 : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) hpos1 hsqrtA
        _ = 2 * (Real.sqrt 2 * Real.sqrt 3) * (N : ℝ) ^ (-(5 / 100 : ℝ)) := by
            rw [Real.rpow_neg hN0.le]
            have hs3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
            have hNpne : (N : ℝ) ^ (5 / 100 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
            field_simp [hs3ne, hNpne]
        _ ≤ 5 * (N : ℝ) ^ (-(5 / 100 : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hsq : (2 * (Real.sqrt 2 * Real.sqrt 3)) ^ 2 ≤ 5 ^ 2 := by
              have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
              have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
              nlinarith
            nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
    have hlog1 : Real.log (N : ℝ) + 1 ≤ 200 * (N : ℝ) ^ (1 / 100 : ℝ) := by
      have hlp := hlog_pow N hN
      have h1p : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
      linarith
    have hlog_nn : 0 ≤ Real.log (N : ℝ) + 1 := by
      have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1; linarith
    calc
      (∑ a ∈ Finset.Ioc Acut k, (1 : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) * (Real.log (N : ℝ) + 1)
        ≤ (5 * (N : ℝ) ^ (-(5 / 100 : ℝ))) * (200 * (N : ℝ) ^ (1 / 100 : ℝ)) :=
          mul_le_mul (hsum.trans hdiv) hlog1 hlog_nn (by positivity)
      _ = 1000 * ((N : ℝ) ^ (-(5 / 100 : ℝ)) * (N : ℝ) ^ (1 / 100 : ℝ)) := by ring
      _ = 1000 * (N : ℝ) ^ (-(4 / 100 : ℝ)) := by
          rw [← Real.rpow_add hN0]; norm_num
      _ ≤ 2000 * (N : ℝ) ^ (-(4 / 100 : ℝ)) := by
          have hnn : 0 ≤ (N : ℝ) ^ (-(4 / 100 : ℝ)) := by positivity
          linarith
  linarith

/-- Full `term2` bound in the middle dyadic range `N^{0.48} < 2^j < N^{0.51}`. -/
theorem term2_mid_bound (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N j : ℕ, 1000 ≤ N →
      N ^ (96 : ℕ) < (2 ^ j) ^ (200 : ℕ) →
      N ^ (98 : ℕ) * (2 ^ j) ^ (200 : ℕ) < N ^ (200 : ℕ) →
      |term2 N j| ≤ C * (N : ℝ) ^ (96 / 100 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨C0, hC0, hM⟩ := moebius_div_totient_Icc_bound hGRH
  refine ⟨3 * C0, by positivity, fun N j hN h2j_lo _h2j_hi => ?_⟩
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  -- Swap sums over q and n
  have hswap : term2 N j =
      ∑ n ∈ Finset.Ico 1 N,
        ArithmeticFunction.vonMangoldt n * ((ArithmeticFunction.moebius (N - n) : ℤ) : ℝ) *
          (∑ q ∈ (qSet N j).filter (fun q =>
            N ^ (98 : ℕ) * q ^ (200 : ℕ) < (N - n) ^ (200 : ℕ) ∧
            (N - n) ^ (200 : ℕ) ≤ N ^ (99 : ℕ) * q ^ (200 : ℕ)),
            (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) *
              Real.log ((q : ℝ) / ((N - n : ℕ) : ℝ))) := by
    unfold term2 nSet
    have h1 :
        (∑ q ∈ qSet N j, ∑ n ∈ (Finset.Ico 1 N).filter (fun n =>
            N ^ (98 : ℕ) * q ^ (200 : ℕ) < (N - n) ^ (200 : ℕ) ∧
            (N - n) ^ (200 : ℕ) ≤ N ^ (99 : ℕ) * q ^ (200 : ℕ)),
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) *
            ArithmeticFunction.vonMangoldt n *
            ((ArithmeticFunction.moebius (N - n) : ℤ) : ℝ) *
            Real.log ((q : ℝ) / ((N - n : ℕ) : ℝ)) *
            (1 / (Nat.totient q : ℝ))) =
        ∑ q ∈ qSet N j, ∑ n ∈ Finset.Ico 1 N,
          if N ^ (98 : ℕ) * q ^ (200 : ℕ) < (N - n) ^ (200 : ℕ) ∧
              (N - n) ^ (200 : ℕ) ≤ N ^ (99 : ℕ) * q ^ (200 : ℕ) then
            ((ArithmeticFunction.moebius q : ℤ) : ℝ) *
              ArithmeticFunction.vonMangoldt n *
              ((ArithmeticFunction.moebius (N - n) : ℤ) : ℝ) *
              Real.log ((q : ℝ) / ((N - n : ℕ) : ℝ)) *
              (1 / (Nat.totient q : ℝ))
          else 0 := by
      refine Finset.sum_congr rfl fun q _ => Finset.sum_filter _ _
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [hswap]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hinner : ∀ n ∈ Finset.Ico 1 N,
      |ArithmeticFunction.vonMangoldt n * ((ArithmeticFunction.moebius (N - n) : ℤ) : ℝ) *
        (∑ q ∈ (qSet N j).filter (fun q =>
          N ^ (98 : ℕ) * q ^ (200 : ℕ) < (N - n) ^ (200 : ℕ) ∧
          (N - n) ^ (200 : ℕ) ≤ N ^ (99 : ℕ) * q ^ (200 : ℕ)),
          (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) *
            Real.log ((q : ℝ) / ((N - n : ℕ) : ℝ)))| ≤
      3 * C0 * (N : ℝ) ^ (-(4 / 100 : ℝ)) * (Real.log (N : ℝ)) ^ 2 := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Ico.mp hn
    let m := N - n
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hmN : m ≤ N := Nat.sub_le N n
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hlogm0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
    have hlogmN : Real.log (m : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hm0 (by exact_mod_cast hmN)
    let S := (qSet N j).filter (fun q =>
      N ^ (98 : ℕ) * q ^ (200 : ℕ) < m ^ (200 : ℕ) ∧
      m ^ (200 : ℕ) ≤ N ^ (99 : ℕ) * q ^ (200 : ℕ))
    have hqsum :
        |∑ q ∈ S, (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) *
            Real.log ((q : ℝ) / (m : ℝ))| ≤
          3 * C0 * (N : ℝ) ^ (-(4 / 100 : ℝ)) * Real.log (N : ℝ) := by
      rcases S.eq_empty_or_nonempty with hE | hne
      · rw [hE, Finset.sum_empty, abs_zero]; positivity
      · let a0 := S.min' hne
        let b0 := S.max' hne
        have ha0_mem : a0 ∈ S := S.min'_mem hne
        have hb0_mem : b0 ∈ S := S.max'_mem hne
        have ha0b0 : a0 ≤ b0 := S.min'_le b0 hb0_mem
        have ha0_q : a0 ∈ qSet N j := (Finset.mem_filter.mp ha0_mem).1
        have hb0_q : b0 ∈ qSet N j := (Finset.mem_filter.mp hb0_mem).1
        have h2j_a0 : 2 ^ j ≤ a0 := (Finset.mem_filter.mp ha0_q).2.2.1
        have hb0_2j : b0 < 2 ^ (j + 1) := (Finset.mem_filter.mp hb0_q).2.2.2
        have hb0_N : b0 < N := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb0_q).1).2
        have ha0_1 : 1 ≤ a0 := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha0_q).1).1
        have hS_eq : S = (Finset.Icc a0 b0).filter (fun q => Nat.Coprime q N) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · intro hq
            have hqq := (Finset.mem_filter.mp hq).1
            exact ⟨⟨S.min'_le q hq, S.le_max' q hq⟩, (Finset.mem_filter.mp hqq).2.1⟩
          · rintro ⟨⟨hqa, hqb⟩, hqN⟩
            have ha0_cond := (Finset.mem_filter.mp ha0_mem).2
            have hb0_cond := (Finset.mem_filter.mp hb0_mem).2
            have hq1 : 1 ≤ q := ha0_1.trans hqa
            have hqNlt : q < N := lt_of_le_of_lt hqb hb0_N
            have hq_2j1 : 2 ^ j ≤ q := h2j_a0.trans hqa
            have hq_2j2 : q < 2 ^ (j + 1) := lt_of_le_of_lt hqb hb0_2j
            have hpow_le : q ^ (200 : ℕ) ≤ b0 ^ (200 : ℕ) := Nat.pow_le_pow_left hqb 200
            have hpow_ge : a0 ^ (200 : ℕ) ≤ q ^ (200 : ℕ) := Nat.pow_le_pow_left hqa 200
            have hcond1 : N ^ (98 : ℕ) * q ^ (200 : ℕ) < m ^ (200 : ℕ) :=
              lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow_le) hb0_cond.1
            have hcond2 : m ^ (200 : ℕ) ≤ N ^ (99 : ℕ) * q ^ (200 : ℕ) :=
              ha0_cond.2.trans (Nat.mul_le_mul_left _ hpow_ge)
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_Ico.mpr ⟨hq1, hqNlt⟩, hqN, hq_2j1, hq_2j2⟩, hcond1, hcond2⟩
        rw [hS_eq]
        have hsplit_log :
            (∑ q ∈ (Finset.Icc a0 b0).filter (fun q => Nat.Coprime q N),
              (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) *
                Real.log ((q : ℝ) / (m : ℝ))) =
            (∑ q ∈ Finset.Icc a0 b0,
              (if Nat.Coprime q N then ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) else 0) *
                Real.log (q : ℝ)) -
            Real.log (m : ℝ) *
              (∑ q ∈ (Finset.Icc a0 b0).filter (fun q => Nat.Coprime q N),
                ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) := by
          rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hq1 : 1 ≤ q := ha0_1.trans (Finset.mem_Icc.mp hq).1
          have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
          split_ifs
          · rw [Real.log_div hq0.ne' hm0.ne']; ring
          · ring
        rw [hsplit_log]
        have hpart1 :
            |∑ q ∈ Finset.Icc a0 b0,
              (if Nat.Coprime q N then ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) else 0) *
                Real.log (q : ℝ)| ≤
            2 * C0 * (N : ℝ) ^ (-(4 / 100 : ℝ)) * Real.log (N : ℝ) := by
          have habel := abel_sum_Icc_monotone_nonneg (g := fun q : ℕ => Real.log (q : ℝ)) ha0b0
            (show 0 ≤ C0 * (N : ℝ) ^ (-(4 / 100 : ℝ)) by positivity)
            (fun q hq => Real.log_nonneg (by exact_mod_cast (ha0_1.trans (Finset.mem_Icc.mp hq).1)))
            (fun q hq => by
              have hq1 : 1 ≤ q := ha0_1.trans (Finset.mem_Ico.mp hq).1
              have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
              exact Real.log_le_log hq0 (by push_cast; linarith))
            (fun u hu => by
              rw [← Finset.sum_filter]
              obtain ⟨ha0u, hub0⟩ := Finset.mem_Icc.mp hu
              exact hM N j a0 u hN h2j_lo h2j_a0 ha0u (lt_of_le_of_lt hub0 hb0_2j) (lt_of_le_of_lt hub0 hb0_N))
          refine habel.trans ?_
          have hlogb : Real.log (b0 : ℝ) ≤ Real.log (N : ℝ) :=
            Real.log_le_log (by exact_mod_cast (ha0_1.trans ha0b0)) (by exact_mod_cast hb0_N.le)
          have hnn : 0 ≤ C0 * (N : ℝ) ^ (-(4 / 100 : ℝ)) := by positivity
          nlinarith
        have hpart2 :
            |Real.log (m : ℝ) *
              (∑ q ∈ (Finset.Icc a0 b0).filter (fun q => Nat.Coprime q N),
                ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ))| ≤
            C0 * (N : ℝ) ^ (-(4 / 100 : ℝ)) * Real.log (N : ℝ) := by
          rw [abs_mul, abs_of_nonneg hlogm0]
          have hbm := hM N j a0 b0 hN h2j_lo h2j_a0 ha0b0 hb0_2j hb0_N
          calc
            Real.log (m : ℝ) * |∑ q ∈ (Finset.Icc a0 b0).filter (fun q => Nat.Coprime q N),
                ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)|
              ≤ Real.log (N : ℝ) * (C0 * (N : ℝ) ^ (-(4 / 100 : ℝ))) :=
                mul_le_mul hlogmN hbm (abs_nonneg _) hlogN0
            _ = C0 * (N : ℝ) ^ (-(4 / 100 : ℝ)) * Real.log (N : ℝ) := by ring
        exact (abs_sub _ _).trans (by linarith)
    rw [abs_mul, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hL : ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) :=
      vonMangoldt_le_log_of_lt hnN (by omega)
    have hmu1 := abs_moebius_real_le_one (N - n)
    have hL0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hnn3 : 0 ≤ 3 * C0 * (N : ℝ) ^ (-(4 / 100 : ℝ)) * Real.log (N : ℝ) := by positivity
    calc
      ArithmeticFunction.vonMangoldt n * |((ArithmeticFunction.moebius (N - n) : ℤ) : ℝ)| *
          |∑ q ∈ S, _|
        ≤ Real.log (N : ℝ) * 1 * (3 * C0 * (N : ℝ) ^ (-(4 / 100 : ℝ)) * Real.log (N : ℝ)) := by
          gcongr
      _ = 3 * C0 * (N : ℝ) ^ (-(4 / 100 : ℝ)) * (Real.log (N : ℝ)) ^ 2 := by ring
  calc
    ∑ n ∈ Finset.Ico 1 N, _
      ≤ ∑ _n ∈ Finset.Ico 1 N, (3 * C0 * (N : ℝ) ^ (-(4 / 100 : ℝ)) * (Real.log (N : ℝ)) ^ 2) :=
        Finset.sum_le_sum hinner
    _ = ((Finset.Ico 1 N).card : ℝ) * (3 * C0 * (N : ℝ) ^ (-(4 / 100 : ℝ)) * (Real.log (N : ℝ)) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (3 * C0 * (N : ℝ) ^ (-(4 / 100 : ℝ)) * (Real.log (N : ℝ)) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Nat.card_Ico]
        exact_mod_cast Nat.sub_le N 1
    _ = 3 * C0 * ((N : ℝ) * (N : ℝ) ^ (-(4 / 100 : ℝ))) * (Real.log (N : ℝ)) ^ 2 := by ring
    _ = 3 * C0 * (N : ℝ) ^ (96 / 100 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        have hpow : (N : ℝ) * (N : ℝ) ^ (-(4 / 100 : ℝ)) = (N : ℝ) ^ (96 / 100 : ℝ) := by
          rw [show (N : ℝ) * (N : ℝ) ^ (-(4 / 100 : ℝ)) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(4 / 100 : ℝ)) by
            rw [Real.rpow_one], ← Real.rpow_add hN0]
          norm_num
        rw [hpow]

end
end RedAMovingCut
