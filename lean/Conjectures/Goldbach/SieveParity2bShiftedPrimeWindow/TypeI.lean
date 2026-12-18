import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.Patterns

/-
Adapted under Apache-2.0 from caciniep (CacinieP), CGandGameEngineLearner/goldbach-proofs.
lean/Conjectures/SieveParity/SignedTitchmarshGrhClosure.lean
Commit 9ceab88e854e5bfe7d77d07ac1ac39e82c2204fa.
Changes include splitting out the required lemmas into a new namespace for the window problem.
The weight can be any divisor-bounded coefficient satisfying the displayed progression estimate.
-/

open scoped BigOperators Classical

namespace ShiftedPrimeWindow

/- The progression estimate is uniform in the reflected interval (H - X, H).
This also covers the shorter intervals introduced by summation by parts. -/
def APBound (C : ℝ) (H X : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ M c : ℕ, 1 ≤ M →
    |∑ n ∈ (Finset.Ioo (H - X) H).filter (fun n => n % M = c % M), g n| ≤
      C * (M : ℝ) ^ ((2 : ℝ) / 1000) * ((H : ℝ) + 1) ^ ((77 : ℝ) / 100)

set_option maxHeartbeats 4000000 in
lemma eventually_typeI_thresholds (K_r A : ℝ) (hKr : 10 ≤ K_r) (_hA : 0 < A) :
    ∃ H₀ : ℕ, 16 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
      let L := Real.log (H : ℝ)
      let r := max 2 ⌈K_r * (Real.log L + 30) + 1⌉₊
      16 ≤ L ∧
      2 * (r : ℝ) * L ^ ((1 : ℝ) / 2) ≤ L / 100 ∧
      ((2 * r + 1 : ℕ) : ℝ) * (Real.exp (L ^ ((1 : ℝ) / 2)) + 1) ^ (2 * r) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) ∧
      L ^ (A + 1) ≤ (H : ℝ) ^ ((15 : ℝ) / 100) := by
  have htendL : Filter.Tendsto (fun H : ℕ => Real.log (H : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ H : ℕ in Filter.atTop, 16 ≤ Real.log (H : ℝ) :=
    htendL.eventually (Filter.eventually_ge_atTop 16)
  have hll_small : ∀ᶠ H : ℕ in Filter.atTop,
      Real.log (Real.log (H : ℝ)) ≤ (Real.log (H : ℝ)) ^ ((1 : ℝ) / 4) := by
    have hlt := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).bound
      (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [htendL.eventually hlt, htendL.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with H hH hL1
    have h1' : 0 ≤ Real.log (Real.log (H : ℝ)) := Real.log_nonneg hL1
    have h2' : 0 ≤ (Real.log (H : ℝ)) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg h1', Real.norm_of_nonneg h2', one_mul] at hH
    exact hH
  have hL14_big : ∀ᶠ H : ℕ in Filter.atTop,
      600 * (K_r * 31 + 2) ≤ (Real.log (H : ℝ)) ^ ((1 : ℝ) / 4) :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp htendL).eventually
      (Filter.eventually_ge_atTop _)
  have h4 : ∀ᶠ H : ℕ in Filter.atTop, (Real.log (H : ℝ)) ^ (A + 1) ≤ (H : ℝ) ^ ((15 : ℝ) / 100) := by
    have hlt := (isLittleO_log_rpow_rpow_atTop (A + 1) (show (0 : ℝ) < 15 / 100 by norm_num)).bound
      (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hlt, h1, Filter.eventually_ge_atTop 4] with H hH hL16 hH4
    have h1' : 0 ≤ (Real.log (H : ℝ)) ^ (A + 1) := Real.rpow_nonneg (by linarith) _
    have h2' : 0 ≤ (H : ℝ) ^ ((15 : ℝ) / 100) := by positivity
    rw [Real.norm_of_nonneg h1', Real.norm_of_nonneg h2', one_mul] at hH
    exact hH
  have hev : ∀ᶠ H : ℕ in Filter.atTop,
      let L := Real.log (H : ℝ)
      let r := max 2 ⌈K_r * (Real.log L + 30) + 1⌉₊
      16 ≤ L ∧
      2 * (r : ℝ) * L ^ ((1 : ℝ) / 2) ≤ L / 100 ∧
      ((2 * r + 1 : ℕ) : ℝ) * (Real.exp (L ^ ((1 : ℝ) / 2)) + 1) ^ (2 * r) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) ∧
      L ^ (A + 1) ≤ (H : ℝ) ^ ((15 : ℝ) / 100) := by
    filter_upwards [h1, hll_small, hL14_big, h4, Filter.eventually_ge_atTop 16] with H hL16 hll hL14 hLA hH16
    intro L r
    have hLpos : (0 : ℝ) < L := by linarith
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hll0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    have hKr0 : 0 ≤ K_r := by linarith
    have harg_ge2 : (2 : ℝ) ≤ K_r * (Real.log L + 30) + 1 := by nlinarith
    have hceil_ge2 : 2 ≤ ⌈K_r * (Real.log L + 30) + 1⌉₊ := by
      exact_mod_cast harg_ge2.trans (Nat.le_ceil _)
    have hr_eq : r = ⌈K_r * (Real.log L + 30) + 1⌉₊ := max_eq_right hceil_ge2
    have hL14_ge1 : (1 : ℝ) ≤ L ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
    have hL12_ge1 : (1 : ℝ) ≤ L ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
    have hr_le : (r : ℝ) ≤ (K_r * 31 + 2) * L ^ ((1 : ℝ) / 4) := by
      rw [hr_eq]
      have hlt : (⌈K_r * (Real.log L + 30) + 1⌉₊ : ℝ) < K_r * (Real.log L + 30) + 1 + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      nlinarith [hll, hL14_ge1, hlt, hKr0]
    have hprod : L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 2) = L := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; norm_num
    have hbd_strong : 2 * (r : ℝ) * (L ^ ((1 : ℝ) / 2) + 2) ≤ L / 100 := by
      calc 2 * (r : ℝ) * (L ^ ((1 : ℝ) / 2) + 2)
          ≤ 2 * ((K_r * 31 + 2) * L ^ ((1 : ℝ) / 4)) * (3 * L ^ ((1 : ℝ) / 2)) := by
            have : L ^ ((1 : ℝ) / 2) + 2 ≤ 3 * L ^ ((1 : ℝ) / 2) := by linarith
            gcongr
        _ = (600 * (K_r * 31 + 2)) * L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 2) / 100 := by ring
        _ ≤ L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 2) / 100 := by gcongr
        _ = L / 100 := by rw [hprod]
    have hbd_weak : 2 * (r : ℝ) * L ^ ((1 : ℝ) / 2) ≤ L / 100 := by
      have : 0 ≤ 2 * (r : ℝ) := by positivity
      nlinarith
    have hbd_exp : ((2 * r + 1 : ℕ) : ℝ) * (Real.exp (L ^ ((1 : ℝ) / 2)) + 1) ^ (2 * r) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := by
      have h2r_le : ((2 * r + 1 : ℕ) : ℝ) ≤ Real.exp (2 * (r : ℝ)) := by
        have := Real.add_one_le_exp (2 * (r : ℝ)); push_cast; linarith
      have hexp1 : Real.exp (L ^ ((1 : ℝ) / 2)) + 1 ≤ Real.exp (L ^ ((1 : ℝ) / 2) + 1) := by
        rw [Real.exp_add]
        have h1e : (1 : ℝ) ≤ Real.exp (L ^ ((1 : ℝ) / 2)) := Real.one_le_exp (by positivity)
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        nlinarith
      calc ((2 * r + 1 : ℕ) : ℝ) * (Real.exp (L ^ ((1 : ℝ) / 2)) + 1) ^ (2 * r)
          ≤ Real.exp (2 * (r : ℝ)) * (Real.exp (L ^ ((1 : ℝ) / 2) + 1)) ^ (2 * r) := by gcongr
        _ = Real.exp (2 * (r : ℝ)) * Real.exp ((2 * r : ℕ) * (L ^ ((1 : ℝ) / 2) + 1)) := by
            rw [← Real.exp_nat_mul]
        _ = Real.exp (2 * (r : ℝ) * (L ^ ((1 : ℝ) / 2) + 2)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
        _ ≤ Real.exp (L / 100) := Real.exp_le_exp.mpr hbd_strong
        _ = (H : ℝ) ^ ((1 : ℝ) / 100) := by rw [Real.rpow_def_of_pos hHpos]; congr 1; ring
    exact ⟨hL16, hbd_weak, hbd_exp, hLA⟩
  obtain ⟨H₀, hH₀⟩ := Filter.eventually_atTop.mp hev
  exact ⟨max H₀ 16, le_max_right _ _, fun H hH => hH₀ H (le_trans (le_max_left _ _) hH)⟩

set_option maxHeartbeats 4000000 in
lemma typeI_stepA_smooth_trunc_err {k H X : ℕ} {A C_rk : ℝ}
    (hk : 1 ≤ k) (hH : 16 ≤ H) (hXH : X ≤ H) (hL16 : 16 ≤ Real.log (H : ℝ)) (hCrk : 0 < C_rk)
    (g : ℕ → ℝ) (hg : ∀ u, |g u| ≤ (tauK k u : ℝ)) (Q : Finset ℕ) (a : ℕ → ℝ)
    (ha_bd : ∀ q ∈ Finset.Icc 1 (⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ ^ 4), |a q| ≤ Real.log (H : ℝ))
    (hrk : (((Finset.Ioo 0 H).filter (fun n => ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ <
      smoothPart (Real.exp ((Real.log (H : ℝ)) ^ ((3 : ℝ) / 4))) n)).card : ℝ) ≤
      C_rk * (H : ℝ) / (Real.log (H : ℝ)) ^ (2 * A + ((81 + k ^ 4 : ℕ) : ℝ) + 4)) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
    let mobTr : ℕ → ℝ := fun h =>
      ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ z),
        (ArithmeticFunction.moebius d : ℝ)
    |(∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
          (h = 1 ∨ z < (h.minFac : ℝ)) ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
          g (H - q * h)) -
      (∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
          mobTr h * g (H - q * h))| ≤
      2 * Real.sqrt (C_rk * (2 : ℝ) ^ (81 + k ^ 4)) * (H : ℝ) / L ^ A := by
  classical
  intro L z W mobTr
  set E_tau : ℕ := 81 + k ^ 4
  set A_rk : ℝ := 2 * A + (E_tau : ℝ) + 4
  set isZsm : ℕ → Prop := fun d => ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ z
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) < L := by linarith
  have hdiff_eq :
      (∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
          ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
            (h = 1 ∨ z < (h.minFac : ℝ)) ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
            g (H - q * h)) -
        (∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
          ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
            mobTr h * g (H - q * h)) =
      ∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
          ((if h = 1 ∨ z < (h.minFac : ℝ) then (1 : ℝ) else 0) - mobTr h) * g (H - q * h) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_sub]; congr 1
    have h1 : ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (h = 1 ∨ z < (h.minFac : ℝ)) ∧
        (∀ p ∈ Q, ¬ p ∣ (H - q * h))), g (H - q * h) =
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
          (if h = 1 ∨ z < (h.minFac : ℝ) then (1 : ℝ) else 0) * g (H - q * h) := by
      have hfilt : ((Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h)))).filter
          (fun h => h = 1 ∨ z < (h.minFac : ℝ)) =
          (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (h = 1 ∨ z < (h.minFac : ℝ)) ∧
            (∀ p ∈ Q, ¬ p ∣ (H - q * h))) := by
        ext h; simp only [Finset.mem_filter]; tauto
      conv_lhs => rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun h _ => by split_ifs <;> ring
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ => by ring
  have hmob_eq : ∀ h : ℕ, 1 ≤ h → smoothPart z h ≤ W →
      mobTr h = if h = 1 ∨ z < (h.minFac : ℝ) then (1 : ℝ) else 0 := by
    intro h hh1 hsmW
    have hh0 : h ≠ 0 := by omega
    have hset : (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ isZsm d) = (smoothPart z h).divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hdh, hdsm⟩
        exact ⟨(dvd_smoothPart_iff hh0).mpr ⟨hdh, hdsm⟩, (smoothPart_pos hh0).ne'⟩
      · rintro ⟨hdsm, _⟩
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdsm (smoothPart_pos hh0)
        have hdW : d ≤ W := (Nat.le_of_dvd (smoothPart_pos hh0) hdsm).trans hsmW
        have hpair := (dvd_smoothPart_iff hh0).mp hdsm
        exact ⟨⟨hd1, hdW⟩, hpair.1, hpair.2⟩
    dsimp only [mobTr]
    rw [hset, sum_moebius_divisors_real]
    have hiff := smoothPart_eq_one_iff_isRough (z := z) hh0
    by_cases hs1 : smoothPart z h = 1
    · have hrough := hiff.mp hs1; simp only [hs1, hrough, ↓reduceIte]
    · have hnrough : ¬ (h = 1 ∨ z < (h.minFac : ℝ)) := fun h1 => hs1 (hiff.mpr h1)
      simp only [hs1, hnrough, ↓reduceIte]
  have hmob_abs : ∀ h : ℕ, 1 ≤ h →
      |(if h = 1 ∨ z < (h.minFac : ℝ) then (1 : ℝ) else 0) - mobTr h| ≤ 2 * (tauK 2 h : ℝ) := by
    intro h hh1
    have h1 : |if h = 1 ∨ z < (h.minFac : ℝ) then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
    have h2 : |mobTr h| ≤ (h.divisors.card : ℝ) := by
      dsimp only [mobTr]
      have hsub_d : (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ isZsm d) ⊆ h.divisors := by
        intro d hd
        exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2.1, by omega⟩
      calc |∑ d ∈ (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ isZsm d), (ArithmeticFunction.moebius d : ℝ)|
          ≤ ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ isZsm d), |(ArithmeticFunction.moebius d : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ isZsm d), (1 : ℝ) :=
            Finset.sum_le_sum fun d _ => abs_moebius_real_le_one d
        _ = (((Finset.Icc 1 W).filter (fun d => d ∣ h ∧ isZsm d)).card : ℝ) := by simp
        _ ≤ (h.divisors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_d
    have htau2 : (h.divisors.card : ℝ) = (tauK 2 h : ℝ) := by rw [tauK_two]
    have htau1 : (1 : ℝ) ≤ (tauK 2 h : ℝ) := by
      rw [tauK_two]; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    have htri := abs_sub (if h = 1 ∨ z < (h.minFac : ℝ) then (1 : ℝ) else 0) (mobTr h)
    linarith
  set S_tail := (Finset.Ioo 0 H).filter (fun w => W < smoothPart z w)
  have htriA :
      |∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
          ((if h = 1 ∨ z < (h.minFac : ℝ) then (1 : ℝ) else 0) - mobTr h) * g (H - q * h)| ≤
      2 * L * ∑ w ∈ S_tail, (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ) := by
    calc _ ≤ ∑ q ∈ Finset.Icc 1 (W ^ 4), |a q| *
            ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
              |((if h = 1 ∨ z < (h.minFac : ℝ) then (1 : ℝ) else 0) - mobTr h)| * |g (H - q * h)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => ?_)
          rw [abs_mul]
      _ ≤ ∑ q ∈ Finset.Icc 1 (W ^ 4), L *
            ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H ∧ W < smoothPart z (q * h)),
              (2 * (tauK 2 h : ℝ)) * (tauK k (H - q * h) : ℝ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
          refine mul_le_mul (ha_bd q hq) ?_ (Finset.sum_nonneg fun _ _ => by positivity) hLpos.le
          have hsub_h : ((Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h)))).filter
              (fun h => W < smoothPart z h) ⊆
              (Finset.Ioo 0 H).filter (fun h => q * h < H ∧ W < smoothPart z (q * h)) := by
            intro h hh
            rcases Finset.mem_filter.mp hh with ⟨hh1, hsmh⟩
            rcases Finset.mem_filter.mp hh1 with ⟨hhI, hqhX, _⟩
            have hh0 : h ≠ 0 := by have := (Finset.mem_Ioo.mp hhI).1; omega
            have hdvd := smoothPart_dvd_smoothPart_mul (z := z) (by omega : q ≠ 0) hh0
            have hle := Nat.le_of_dvd (smoothPart_pos (mul_ne_zero (by omega) hh0)) hdvd
            exact Finset.mem_filter.mpr ⟨hhI, lt_of_lt_of_le hqhX hXH, lt_of_lt_of_le hsmh hle⟩
          calc ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
                  |((if h = 1 ∨ z < (h.minFac : ℝ) then (1 : ℝ) else 0) - mobTr h)| * |g (H - q * h)|
              = ∑ h ∈ ((Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h)))).filter
                  (fun h => W < smoothPart z h),
                  |((if h = 1 ∨ z < (h.minFac : ℝ) then (1 : ℝ) else 0) - mobTr h)| * |g (H - q * h)| := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun h hh hnot => ?_
                have hleW : smoothPart z h ≤ W := by
                  by_contra hgt; exact hnot (Finset.mem_filter.mpr ⟨hh, by omega⟩)
                have hh1 : 1 ≤ h := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hh).1).1
                rw [hmob_eq h hh1 hleW, sub_self, abs_zero, zero_mul]
            _ ≤ ∑ h ∈ ((Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h)))).filter
                  (fun h => W < smoothPart z h),
                  (2 * (tauK 2 h : ℝ)) * (tauK k (H - q * h) : ℝ) := by
                refine Finset.sum_le_sum fun h hh => ?_
                have hh1 : 1 ≤ h := (Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).1).1
                exact mul_le_mul (hmob_abs h hh1) (hg _) (abs_nonneg _) (by positivity)
            _ ≤ ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H ∧ W < smoothPart z (q * h)),
                  (2 * (tauK 2 h : ℝ)) * (tauK k (H - q * h) : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_h fun _ _ _ => by positivity
      _ ≤ 2 * L * ∑ w ∈ S_tail, (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ) := by
          have hpull : ∑ q ∈ Finset.Icc 1 (W ^ 4), L *
              ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H ∧ W < smoothPart z (q * h)),
                (2 * (tauK 2 h : ℝ)) * (tauK k (H - q * h) : ℝ) =
              2 * L * ∑ p ∈ (Finset.Icc 1 (W ^ 4) ×ˢ Finset.Ioo 0 H).filter
                (fun p => p.1 * p.2 < H ∧ W < smoothPart z (p.1 * p.2)),
                (tauK 2 p.2 : ℝ) * (tauK k (H - p.1 * p.2) : ℝ) := by
            rw [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            conv_lhs => rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun h _ => by split_ifs <;> ring
          rw [hpull]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          set Pset := (Finset.Icc 1 (W ^ 4) ×ˢ Finset.Ioo 0 H).filter
            (fun p => p.1 * p.2 < H ∧ W < smoothPart z (p.1 * p.2))
          have hmaps : ∀ p ∈ Pset, p.1 * p.2 ∈ S_tail := by
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpP, hlt, hsm⟩
            rcases Finset.mem_product.mp hpP with ⟨hq, hh⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr
              ⟨Nat.mul_pos (Finset.mem_Icc.mp hq).1 (Finset.mem_Ioo.mp hh).1, hlt⟩, hsm⟩
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_le_sum fun w hw => ?_
          have hw1 : 1 ≤ w := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hw).1).1
          have hfib : ∑ p ∈ Pset.filter (fun p => p.1 * p.2 = w),
              (tauK 2 p.2 : ℝ) * (tauK k (H - p.1 * p.2) : ℝ) ≤
              (∑ q ∈ w.divisors, (tauK 2 (w / q) : ℝ)) * (tauK k (H - w) : ℝ) := by
            rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2],
              ← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            have hinj : Set.InjOn Prod.fst ((Pset.filter (fun p => p.1 * p.2 = w)) : Set (ℕ × ℕ)) := by
              intro a ha b hb hab
              have haeq := (Finset.mem_filter.mp ha).2
              have hbeq := (Finset.mem_filter.mp hb).2
              have ha1 : 1 ≤ a.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp
                (Finset.mem_filter.mp ha).1).1).1).1
              exact Prod.ext hab (Nat.eq_of_mul_eq_mul_left ha1 (by rw [haeq, ← hbeq, hab]))
            have hsub_d : (Pset.filter (fun p => p.1 * p.2 = w)).image Prod.fst ⊆ w.divisors := by
              intro q hq
              rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
              exact Nat.mem_divisors.mpr ⟨⟨p.2, (Finset.mem_filter.mp hp).2.symm⟩, by omega⟩
            calc ∑ p ∈ Pset.filter (fun p => p.1 * p.2 = w), (tauK 2 p.2 : ℝ)
                = ∑ p ∈ Pset.filter (fun p => p.1 * p.2 = w), (tauK 2 (w / p.1) : ℝ) := by
                  refine Finset.sum_congr rfl fun p hp => ?_
                  have hq1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp
                    (Finset.mem_filter.mp hp).1).1).1).1
                  rw [← (Finset.mem_filter.mp hp).2, Nat.mul_div_cancel_left _ hq1]
              _ = ∑ q ∈ (Pset.filter (fun p => p.1 * p.2 = w)).image Prod.fst, (tauK 2 (w / q) : ℝ) :=
                  (Finset.sum_image (f := fun q => (tauK 2 (w / q) : ℝ)) (g := Prod.fst)
                    (fun a ha b hb hab => hinj ha hb hab)).symm
              _ ≤ ∑ q ∈ w.divisors, (tauK 2 (w / q) : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub_d fun _ _ _ => Nat.cast_nonneg _
          have htau3 : (∑ q ∈ w.divisors, (tauK 2 (w / q) : ℝ)) = (tauK 3 w : ℝ) := by
            rw [tauK_succ]; push_cast; rfl
          rwa [htau3] at hfib
  have hcs : (∑ w ∈ S_tail, (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ)) ^ 2 ≤
      (S_tail.card : ℝ) * ∑ w ∈ Finset.Ioo 0 H, ((tauK 3 w : ℝ) ^ 2 * (tauK k (H - w) : ℝ) ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq S_tail (fun _ => (1 : ℝ))
      (fun w => (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    calc ∑ w ∈ S_tail, ((tauK 3 w : ℝ) * (tauK k (H - w) : ℝ)) ^ 2
        = ∑ w ∈ S_tail, ((tauK 3 w : ℝ) ^ 2 * (tauK k (H - w) : ℝ) ^ 2) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ w ∈ Finset.Ioo 0 H, ((tauK 3 w : ℝ) ^ 2 * (tauK k (H - w) : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  have htauH : ∑ w ∈ Finset.Ioo 0 H, ((tauK 3 w : ℝ) ^ 2 * (tauK k (H - w) : ℝ) ^ 2) ≤
      (H : ℝ) * (L + 1) ^ E_tau := sum_tauK3_tauKk_sq_le k H hk (by omega)
  have hLplus1 : L + 1 ≤ 2 * L := by linarith
  have hsq_bd : (∑ w ∈ S_tail, (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ)) ^ 2 ≤
      (C_rk * (2 : ℝ) ^ E_tau) * ((H : ℝ) / L ^ (A + 1)) ^ 2 := by
    calc (∑ w ∈ S_tail, (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ)) ^ 2
        ≤ (C_rk * (H : ℝ) / L ^ A_rk) * ((H : ℝ) * (L + 1) ^ E_tau) :=
          hcs.trans (mul_le_mul hrk htauH (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
      _ ≤ (C_rk * (H : ℝ) / L ^ A_rk) * ((H : ℝ) * (2 * L) ^ E_tau) := by gcongr
      _ = (C_rk * (2 : ℝ) ^ E_tau) * (H : ℝ) ^ 2 * (L ^ (E_tau : ℝ) / L ^ A_rk) := by
          rw [mul_pow, Real.rpow_natCast]; ring
      _ ≤ (C_rk * (2 : ℝ) ^ E_tau) * (H : ℝ) ^ 2 * (1 / L ^ (2 * A + 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (Real.rpow_pos_of_pos hLpos _), one_mul,
            ← Real.rpow_add hLpos]
          exact Real.rpow_le_rpow_of_exponent_le hL1.le (by dsimp only [A_rk]; linarith)
      _ = (C_rk * (2 : ℝ) ^ E_tau) * ((H : ℝ) / L ^ (A + 1)) ^ 2 := by
          rw [div_pow, ← Real.rpow_natCast (L ^ (A + 1)), ← Real.rpow_mul hLpos.le]
          have : (A + 1) * (2 : ℕ) = 2 * A + 2 := by push_cast; ring
          rw [this]; ring
  have hsum_le : ∑ w ∈ S_tail, (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ) ≤
      Real.sqrt (C_rk * (2 : ℝ) ^ E_tau) * ((H : ℝ) / L ^ (A + 1)) := by
    have h1 := Real.sqrt_le_sqrt hsq_bd
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h1
    exact h1
  rw [hdiff_eq]
  calc _ ≤ 2 * L * (Real.sqrt (C_rk * (2 : ℝ) ^ E_tau) * ((H : ℝ) / L ^ (A + 1))) :=
        htriA.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    _ = 2 * Real.sqrt (C_rk * (2 : ℝ) ^ E_tau) * (H : ℝ) / L ^ A := by
        rw [Real.rpow_add hLpos, Real.rpow_one]
        have hLA : L ^ A ≠ 0 := (Real.rpow_pos_of_pos hLpos A).ne'
        field_simp [hLpos.ne', hLA]

set_option maxHeartbeats 4000000 in
lemma typeI_stepB_bonferroni_err {k H X r : ℕ} {A : ℝ}
    (hk : 1 ≤ k) (hH : 16 ≤ H) (hXH : X ≤ H) (hA : 0 < A) (hL16 : 16 ≤ Real.log (H : ℝ))
    (hr1 : 1 ≤ r)
    (hr_ge : (2 * A + ((81 + k ^ 4 : ℕ) : ℝ) + 120) * (Real.log (Real.log (H : ℝ)) + 30) ≤ ((r - 1 : ℕ) : ℝ))
    (g : ℕ → ℝ) (hg : ∀ u, |g u| ≤ (tauK k u : ℝ)) (Q : Finset ℕ)
    (hQsub : Q ⊆ (Finset.Icc 2 ⌊Real.exp ((Real.log (H : ℝ)) ^ ((1 : ℝ) / 2))⌋₊).filter Nat.Prime)
    (a : ℕ → ℝ) (ha_bd : ∀ q ∈ Finset.Icc 1 (⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ ^ 4), |a q| ≤ Real.log (H : ℝ)) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
    let mobTr : ℕ → ℝ := fun h =>
      ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ z),
        (ArithmeticFunction.moebius d : ℝ)
    let bonf : ℕ → ℝ := fun u =>
      ∑ D ∈ Q.powerset.filter (fun D => D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card * (if (∏ p ∈ D, p) ∣ u then (1 : ℝ) else 0)
    |(∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
          mobTr h * g (H - q * h)) -
      (∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X),
          mobTr h * bonf (H - q * h) * g (H - q * h))| ≤
      Real.sqrt (3 * (2 : ℝ) ^ (81 + k ^ 4)) * (H : ℝ) / L ^ A := by
  classical
  intro L z W mobTr bonf
  set E_tau : ℕ := 81 + k ^ 4
  set K_r : ℝ := 2 * A + (E_tau : ℝ) + 120
  set isZsm : ℕ → Prop := fun d => ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ z
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) < L := by linarith
  have hKr_ge10 : 10 ≤ K_r := by dsimp only [K_r]; linarith
  have hQprime : ∀ p ∈ Q, p.Prime := fun p hp => (Finset.mem_filter.mp (hQsub hp)).2
  have hdiff_eq :
      (∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X),
          mobTr h * bonf (H - q * h) * g (H - q * h)) -
      (∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
          mobTr h * g (H - q * h)) =
      ∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X),
          mobTr h * (bonf (H - q * h) - (if ∀ p ∈ Q, ¬ p ∣ (H - q * h) then (1 : ℝ) else 0)) *
            g (H - q * h) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_sub]; congr 1
    have hA_rew : ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
        mobTr h * g (H - q * h) =
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X),
          mobTr h * (if ∀ p ∈ Q, ¬ p ∣ (H - q * h) then (1 : ℝ) else 0) * g (H - q * h) := by
      have hfilt : ((Finset.Ioo 0 H).filter (fun h => q * h < X)).filter
          (fun h => ∀ p ∈ Q, ¬ p ∣ (H - q * h)) =
          (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))) := by
        ext h; simp only [Finset.mem_filter]; tauto
      conv_lhs => rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun h _ => by split_ifs <;> ring
    rw [hA_rew, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ => by ring
  set B_err : ℕ → ℝ := fun u =>
    ∑ D ∈ Q.powersetCard (2 * r), (if (∏ p ∈ D, p) ∣ u then (1 : ℝ) else 0)
  have hmob_le_tau2 : ∀ h : ℕ, 1 ≤ h → |mobTr h| ≤ (tauK 2 h : ℝ) := by
    intro h hh1
    dsimp only [mobTr]
    have hsub_d : (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ isZsm d) ⊆ h.divisors := by
      intro d hd
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2.1, by omega⟩
    calc |∑ d ∈ (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ isZsm d), (ArithmeticFunction.moebius d : ℝ)|
        ≤ ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ isZsm d), |(ArithmeticFunction.moebius d : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ isZsm d), (1 : ℝ) :=
          Finset.sum_le_sum fun d _ => abs_moebius_real_le_one d
      _ = (((Finset.Icc 1 W).filter (fun d => d ∣ h ∧ isZsm d)).card : ℝ) := by simp
      _ ≤ (h.divisors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_d
      _ = (tauK 2 h : ℝ) := by rw [tauK_two]
  have htriB :
      |∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X),
          mobTr h * (bonf (H - q * h) - (if ∀ p ∈ Q, ¬ p ∣ (H - q * h) then (1 : ℝ) else 0)) *
            g (H - q * h)| ≤
      L * ∑ w ∈ Finset.Ioo 0 H, (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ) * B_err (H - w) := by
    calc _ ≤ ∑ q ∈ Finset.Icc 1 (W ^ 4), L *
            ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H),
              (tauK 2 h : ℝ) * (tauK k (H - q * h) : ℝ) * B_err (H - q * h) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
          rw [abs_mul]
          refine mul_le_mul (ha_bd q hq) ?_ (abs_nonneg _) hLpos.le
          have hsubX : (Finset.Ioo 0 H).filter (fun h => q * h < X) ⊆
              (Finset.Ioo 0 H).filter (fun h => q * h < H) := fun h hh => by
            rcases Finset.mem_filter.mp hh with ⟨hI, hlt⟩
            exact Finset.mem_filter.mpr ⟨hI, lt_of_lt_of_le hlt hXH⟩
          refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h hh => ?_)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsubX fun _ _ _ =>
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
          have hh1 : 1 ≤ h := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hh).1).1
          have hb := bonferroni_even_err_le Q hQprime r hr1 (H - q * h)
          have habs_b : |bonf (H - q * h) - (if ∀ p ∈ Q, ¬ p ∣ (H - q * h) then (1 : ℝ) else 0)| ≤
              B_err (H - q * h) := by
            rw [abs_of_nonneg hb.1]; exact hb.2
          rw [abs_mul, abs_mul]
          exact (mul_le_mul (mul_le_mul (hmob_le_tau2 h hh1) habs_b (abs_nonneg _) (Nat.cast_nonneg _))
            (hg _) (abs_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (le_trans (abs_nonneg _) habs_b))).trans_eq (by ring)
      _ ≤ L * ∑ w ∈ Finset.Ioo 0 H, (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ) * B_err (H - w) := by
          have hpull : ∑ q ∈ Finset.Icc 1 (W ^ 4), L *
              ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H),
                (tauK 2 h : ℝ) * (tauK k (H - q * h) : ℝ) * B_err (H - q * h) =
              L * ∑ p ∈ (Finset.Icc 1 (W ^ 4) ×ˢ Finset.Ioo 0 H).filter (fun p => p.1 * p.2 < H),
                (tauK 2 p.2 : ℝ) * (tauK k (H - p.1 * p.2) : ℝ) * B_err (H - p.1 * p.2) := by
            rw [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            conv_lhs => rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun h _ => by split_ifs <;> ring
          rw [hpull]
          refine mul_le_mul_of_nonneg_left ?_ hLpos.le
          set Pset := (Finset.Icc 1 (W ^ 4) ×ˢ Finset.Ioo 0 H).filter (fun p => p.1 * p.2 < H)
          have hmaps : ∀ p ∈ Pset, p.1 * p.2 ∈ Finset.Ioo 0 H := by
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpP, hlt⟩
            rcases Finset.mem_product.mp hpP with ⟨hq, hh⟩
            exact Finset.mem_Ioo.mpr ⟨Nat.mul_pos (Finset.mem_Icc.mp hq).1 (Finset.mem_Ioo.mp hh).1, hlt⟩
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_le_sum fun w hw => ?_
          have hw1 : 1 ≤ w := (Finset.mem_Ioo.mp hw).1
          have hBnn : 0 ≤ B_err (H - w) := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          have hfib : ∑ p ∈ Pset.filter (fun p => p.1 * p.2 = w),
              (tauK 2 p.2 : ℝ) * (tauK k (H - p.1 * p.2) : ℝ) * B_err (H - p.1 * p.2) ≤
              (∑ q ∈ w.divisors, (tauK 2 (w / q) : ℝ)) * ((tauK k (H - w) : ℝ) * B_err (H - w)) := by
            rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2, mul_assoc],
              ← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) hBnn)
            have hinj : Set.InjOn Prod.fst ((Pset.filter (fun p => p.1 * p.2 = w)) : Set (ℕ × ℕ)) := by
              intro a ha b hb hab
              have haeq := (Finset.mem_filter.mp ha).2
              have hbeq := (Finset.mem_filter.mp hb).2
              have ha1 : 1 ≤ a.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp
                (Finset.mem_filter.mp ha).1).1).1).1
              exact Prod.ext hab (Nat.eq_of_mul_eq_mul_left ha1 (by rw [haeq, ← hbeq, hab]))
            have hsub_d : (Pset.filter (fun p => p.1 * p.2 = w)).image Prod.fst ⊆ w.divisors := by
              intro q hq
              rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
              exact Nat.mem_divisors.mpr ⟨⟨p.2, (Finset.mem_filter.mp hp).2.symm⟩, by omega⟩
            calc ∑ p ∈ Pset.filter (fun p => p.1 * p.2 = w), (tauK 2 p.2 : ℝ)
                = ∑ p ∈ Pset.filter (fun p => p.1 * p.2 = w), (tauK 2 (w / p.1) : ℝ) := by
                  refine Finset.sum_congr rfl fun p hp => ?_
                  have hq1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp
                    (Finset.mem_filter.mp hp).1).1).1).1
                  rw [← (Finset.mem_filter.mp hp).2, Nat.mul_div_cancel_left _ hq1]
              _ = ∑ q ∈ (Pset.filter (fun p => p.1 * p.2 = w)).image Prod.fst, (tauK 2 (w / q) : ℝ) :=
                  (Finset.sum_image (f := fun q => (tauK 2 (w / q) : ℝ)) (g := Prod.fst)
                    (fun a ha b hb hab => hinj ha hb hab)).symm
              _ ≤ ∑ q ∈ w.divisors, (tauK 2 (w / q) : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub_d fun _ _ _ => Nat.cast_nonneg _
          have htau3 : (∑ q ∈ w.divisors, (tauK 2 (w / q) : ℝ)) = (tauK 3 w : ℝ) := by
            rw [tauK_succ]; push_cast; rfl
          rw [htau3, ← mul_assoc] at hfib; exact hfib
  have hLamQ : ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ≤ Real.log L + 30 := by
    set zQ := Real.exp (L ^ ((1 : ℝ) / 2))
    have hL12_4 : (4 : ℝ) ≤ L ^ ((1 : ℝ) / 2) := by
      have h16 : (16 : ℝ) ^ ((1 : ℝ) / 2) = 4 := by
        rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [← h16]; exact Real.rpow_le_rpow (by norm_num) hL16 (by norm_num)
    have hzQ4 : (4 : ℝ) ≤ zQ := le_trans (by linarith [Real.add_one_le_exp (4 : ℝ)]) (Real.exp_le_exp.mpr hL12_4)
    have hfl4 : 4 ≤ ⌊zQ⌋₊ := Nat.le_floor hzQ4
    have hsubQ1 : Q ⊆ (Finset.Icc 1 ⌊zQ⌋₊).filter Nat.Prime := fun p hp => by
      rcases Finset.mem_filter.mp (hQsub hp) with ⟨hI, hpr⟩
      rcases Finset.mem_Icc.mp hI with ⟨h2, hhi⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, hpr⟩
    have hrec := (reciprocal_prime_sum_Icc_bounds ⌊zQ⌋₊ hfl4).2
    have hlogfl : Real.log (⌊zQ⌋₊ : ℝ) ≤ L ^ ((1 : ℝ) / 2) := by
      have hpos : (0 : ℝ) < (⌊zQ⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊zQ⌋₊)
      calc Real.log (⌊zQ⌋₊ : ℝ) ≤ Real.log zQ := Real.log_le_log hpos (Nat.floor_le (by positivity))
        _ = L ^ ((1 : ℝ) / 2) := Real.log_exp _
    have hlogfl_pos : (0 : ℝ) < Real.log (⌊zQ⌋₊ : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊zQ⌋₊))
    have hll : Real.log (Real.log (⌊zQ⌋₊ : ℝ)) ≤ Real.log L := by
      calc Real.log (Real.log (⌊zQ⌋₊ : ℝ))
          ≤ Real.log (L ^ ((1 : ℝ) / 2)) := Real.log_le_log hlogfl_pos hlogfl
        _ = ((1 : ℝ) / 2) * Real.log L := Real.log_rpow hLpos _
        _ ≤ Real.log L := by linarith [Real.log_nonneg hL1.le]
    calc ∑ p ∈ Q, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 1 ⌊zQ⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubQ1 fun _ _ _ => by positivity
      _ ≤ Real.log (Real.log (⌊zQ⌋₊ : ℝ)) + 30 := hrec
      _ ≤ Real.log L + 30 := by linarith
  have h20 : 20 * (Real.log L + 30) ≤ (2 * (r - 1) : ℝ) := by
    have : 0 ≤ Real.log L + 30 := by linarith [Real.log_nonneg hL1.le]
    have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := Nat.cast_sub hr1
    nlinarith [hr_ge, hKr_ge10, hr_cast]
  have hB_sq : ∑ w ∈ Finset.Ioo 0 H, (B_err (H - w)) ^ 2 ≤ 3 * (H : ℝ) / L ^ K_r := by
    have hbij : ∑ w ∈ Finset.Ioo 0 H, (B_err (H - w)) ^ 2 = ∑ u ∈ Finset.Ioo 0 H, (B_err u) ^ 2 := by
      refine Finset.sum_bij (fun w _ => H - w) ?_ ?_ ?_ ?_
      · intro w hw; rcases Finset.mem_Ioo.mp hw with ⟨h1, h2⟩; exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
      · intro a ha b hb hab
        rcases Finset.mem_Ioo.mp ha with ⟨_, ha2⟩; rcases Finset.mem_Ioo.mp hb with ⟨_, hb2⟩; omega
      · intro u hu; rcases Finset.mem_Ioo.mp hu with ⟨hu1, hu2⟩
        exact ⟨H - u, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij]
    have hraw := sum_bonferroni_err_sq_le H r hr1 Q hQprime (Real.log L + 30) hLamQ h20
    have h35 : ((3 : ℝ) / 5) ^ (2 * (r - 1)) ≤ 1 / L ^ K_r := by
      have h925 : (9 : ℝ) / 25 ≤ Real.exp (-1) := by
        rw [Real.exp_neg]
        have he : Real.exp 1 < 25 / 9 := by linarith [Real.exp_one_lt_d9]
        have h1 : (25 / 9 : ℝ)⁻¹ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos 1) he.le
        norm_num at h1; exact h1
      have hpow_le : ((3 : ℝ) / 5) ^ (2 * (r - 1)) ≤ Real.exp (-((r - 1 : ℕ) : ℝ)) := by
        calc ((3 : ℝ) / 5) ^ (2 * (r - 1))
            = (((3 : ℝ) / 5) ^ 2) ^ (r - 1) := by rw [pow_mul]
          _ = ((9 : ℝ) / 25) ^ (r - 1) := by norm_num
          _ ≤ (Real.exp (-1)) ^ (r - 1) := pow_le_pow_left₀ (by norm_num) h925 (r - 1)
          _ = Real.exp (-((r - 1 : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hexp_le : Real.exp (-((r - 1 : ℕ) : ℝ)) ≤ 1 / L ^ K_r := by
        rw [one_div, ← Real.rpow_neg hLpos.le, Real.rpow_def_of_pos hLpos]
        apply Real.exp_le_exp.mpr
        have hKr0 : 0 ≤ K_r := by linarith
        nlinarith [hr_ge, hKr0]
      exact hpow_le.trans hexp_le
    calc ∑ u ∈ Finset.Ioo 0 H, (B_err u) ^ 2
        ≤ 3 * (H : ℝ) * ((3 : ℝ) / 5) ^ (2 * (r - 1)) := hraw
      _ ≤ 3 * (H : ℝ) * (1 / L ^ K_r) := mul_le_mul_of_nonneg_left h35 (by positivity)
      _ = 3 * (H : ℝ) / L ^ K_r := by ring
  have hcsB : (∑ w ∈ Finset.Ioo 0 H, (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ) * B_err (H - w)) ^ 2 ≤
      (3 * (2 : ℝ) ^ E_tau) * ((H : ℝ) / L ^ (A + 1)) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioo 0 H)
      (fun w => (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ)) (fun w => B_err (H - w))
    have htauH : ∑ w ∈ Finset.Ioo 0 H, ((tauK 3 w : ℝ) * (tauK k (H - w) : ℝ)) ^ 2 ≤
        (H : ℝ) * (L + 1) ^ E_tau := by
      have hrew : ∀ w ∈ Finset.Ioo 0 H,
          ((tauK 3 w : ℝ) * (tauK k (H - w) : ℝ)) ^ 2 = (tauK 3 w : ℝ) ^ 2 * (tauK k (H - w) : ℝ) ^ 2 :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hrew]
      exact sum_tauK3_tauKk_sq_le k H hk (by omega)
    have hLplus1 : L + 1 ≤ 2 * L := by linarith
    calc (∑ w ∈ Finset.Ioo 0 H, (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ) * B_err (H - w)) ^ 2
        ≤ ((H : ℝ) * (L + 1) ^ E_tau) * (3 * (H : ℝ) / L ^ K_r) :=
          h1.trans (mul_le_mul htauH hB_sq (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
      _ ≤ ((H : ℝ) * (2 * L) ^ E_tau) * (3 * (H : ℝ) / L ^ K_r) := by gcongr
      _ = (3 * (2 : ℝ) ^ E_tau) * (H : ℝ) ^ 2 * (L ^ (E_tau : ℝ) / L ^ K_r) := by
          rw [mul_pow, Real.rpow_natCast]; ring
      _ ≤ (3 * (2 : ℝ) ^ E_tau) * (H : ℝ) ^ 2 * (1 / L ^ (2 * A + 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (Real.rpow_pos_of_pos hLpos _), one_mul,
            ← Real.rpow_add hLpos]
          exact Real.rpow_le_rpow_of_exponent_le hL1.le (by dsimp only [K_r]; linarith)
      _ = (3 * (2 : ℝ) ^ E_tau) * ((H : ℝ) / L ^ (A + 1)) ^ 2 := by
          rw [div_pow, ← Real.rpow_natCast (L ^ (A + 1)), ← Real.rpow_mul hLpos.le]
          have : (A + 1) * (2 : ℕ) = 2 * A + 2 := by push_cast; ring
          rw [this]; ring
  have hsum_nn : 0 ≤ ∑ w ∈ Finset.Ioo 0 H, (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ) * B_err (H - w) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  have hsum_le : ∑ w ∈ Finset.Ioo 0 H, (tauK 3 w : ℝ) * (tauK k (H - w) : ℝ) * B_err (H - w) ≤
      Real.sqrt (3 * (2 : ℝ) ^ E_tau) * ((H : ℝ) / L ^ (A + 1)) := by
    have h1 := Real.sqrt_le_sqrt hcsB
    rw [Real.sqrt_sq hsum_nn, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h1
    exact h1
  rw [abs_sub_comm, hdiff_eq]
  calc _ ≤ L * (Real.sqrt (3 * (2 : ℝ) ^ E_tau) * ((H : ℝ) / L ^ (A + 1))) :=
        htriB.trans (mul_le_mul_of_nonneg_left hsum_le hLpos.le)
    _ = Real.sqrt (3 * (2 : ℝ) ^ E_tau) * (H : ℝ) / L ^ A := by
        rw [Real.rpow_add hLpos, Real.rpow_one]
        have hLA : L ^ A ≠ 0 := (Real.rpow_pos_of_pos hLpos A).ne'
        field_simp [hLpos.ne', hLA]

set_option maxHeartbeats 4000000 in
lemma typeI_stepC_main_ap_bound {H X r : ℕ} {A C_ap : ℝ}
    (hH : 16 ≤ H) (hXH : X ≤ H) (hL16 : 16 ≤ Real.log (H : ℝ)) (hCap1 : 1 ≤ C_ap)
    (hprod_exp : 2 * (r : ℝ) * (Real.log (H : ℝ)) ^ ((1 : ℝ) / 2) ≤ Real.log (H : ℝ) / 100)
    (hQcnt_exp : ((2 * r + 1 : ℕ) : ℝ) * (Real.exp ((Real.log (H : ℝ)) ^ ((1 : ℝ) / 2)) + 1) ^ (2 * r) ≤
      (H : ℝ) ^ ((1 : ℝ) / 100))
    (hLA1 : (Real.log (H : ℝ)) ^ (A + 1) ≤ (H : ℝ) ^ ((15 : ℝ) / 100))
    (g : ℕ → ℝ) (Q : Finset ℕ)
    (hQsub : Q ⊆ (Finset.Icc 2 ⌊Real.exp ((Real.log (H : ℝ)) ^ ((1 : ℝ) / 2))⌋₊).filter Nat.Prime)
    (a : ℕ → ℝ) (ha_bd : ∀ q ∈ Finset.Icc 1 (⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ ^ 4), |a q| ≤ Real.log (H : ℝ))
    (hap : ∀ (M c : ℕ), 1 ≤ M →
      |∑ n ∈ (Finset.Ioo (H - X) H).filter (fun n => n % M = c % M), g n| ≤
        C_ap * (M : ℝ) ^ ((2 : ℝ) / 1000) * ((H : ℝ) + 1) ^ ((77 : ℝ) / 100)) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
    let mobTr : ℕ → ℝ := fun h =>
      ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ z),
        (ArithmeticFunction.moebius d : ℝ)
    let bonf : ℕ → ℝ := fun u =>
      ∑ D ∈ Q.powerset.filter (fun D => D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card * (if (∏ p ∈ D, p) ∣ u then (1 : ℝ) else 0)
    |∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
      ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X),
        mobTr h * bonf (H - q * h) * g (H - q * h)| ≤
      2 * C_ap * (H : ℝ) / L ^ A := by
  classical
  intro L z W mobTr bonf
  have hLpos : (0 : ℝ) < L := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hQprime : ∀ p ∈ Q, p.Prime := fun p hp => (Finset.mem_filter.mp (hQsub hp)).2
  set isZsm : ℕ → Prop := fun d => ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ z
  set Dset := Q.powerset.filter (fun D => D.card ≤ 2 * r)
  set Zset := (Finset.Icc 1 W).filter isZsm
  have hSB_rew :
      ∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X),
          mobTr h * bonf (H - q * h) * g (H - q * h) =
      ∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ d ∈ Zset, (ArithmeticFunction.moebius d : ℝ) *
          ∑ D ∈ Dset, (-1 : ℝ) ^ D.card *
            ∑ u ∈ (Finset.Ioo (H - X) H).filter (fun u => u % (q * d) = H % (q * d) ∧ (∏ p ∈ D, p) ∣ u),
              g u := by
    refine Finset.sum_congr rfl fun q hq => ?_
    congr 1
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hexp : ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X),
          mobTr h * bonf (H - q * h) * g (H - q * h) =
        ∑ d ∈ Zset, (ArithmeticFunction.moebius d : ℝ) *
          ∑ D ∈ Dset, (-1 : ℝ) ^ D.card *
            ∑ h ∈ ((Finset.Ioo 0 H).filter (fun h => q * h < X)).filter
              (fun h => d ∣ h ∧ (∏ p ∈ D, p) ∣ (H - q * h)),
              g (H - q * h) := by
      have h1 : ∀ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X),
          mobTr h * bonf (H - q * h) * g (H - q * h) =
          ∑ d ∈ Zset, (ArithmeticFunction.moebius d : ℝ) *
            ∑ D ∈ Dset, (-1 : ℝ) ^ D.card *
              (if d ∣ h ∧ (∏ p ∈ D, p) ∣ (H - q * h) then g (H - q * h) else 0) := by
        intro h _
        have hmob : mobTr h = ∑ d ∈ Zset, (ArithmeticFunction.moebius d : ℝ) * (if d ∣ h then (1 : ℝ) else 0) := by
          dsimp only [mobTr, Zset]
          have hfilt : ((Finset.Icc 1 W).filter isZsm).filter (fun d => d ∣ h) =
              (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ isZsm d) := by
            ext d; simp only [Finset.mem_filter]; tauto
          conv_lhs => rw [← hfilt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
        rw [hmob, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        dsimp only [bonf]
        rw [mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun D _ => ?_
        by_cases h1d : d ∣ h <;> by_cases h2D : (∏ p ∈ D, p) ∣ (H - q * h) <;> simp [h1d, h2D]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_filter]
    rw [hexp]
    refine Finset.sum_congr rfl fun d hd => ?_
    congr 1
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    refine Finset.sum_congr rfl fun D _ => ?_
    congr 1
    refine Finset.sum_bij (fun h _ => H - q * h) ?_ ?_ ?_ ?_
    · intro h hh
      rcases Finset.mem_filter.mp hh with ⟨hh1, hdh, hDu⟩
      rcases Finset.mem_filter.mp hh1 with ⟨hhI, hqhX⟩
      have hhpos : 0 < h := (Finset.mem_Ioo.mp hhI).1
      have hqhpos : 0 < q * h := Nat.mul_pos hq1 hhpos
      have hqd_dvd : q * d ∣ q * h := mul_dvd_mul_left q hdh
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ?_, hDu⟩
      have hadd : (H - q * h) + q * h = H := Nat.sub_add_cancel (by omega)
      calc (H - q * h) % (q * d) = ((H - q * h) + q * h) % (q * d) := by
            rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hqd_dvd, add_zero, Nat.mod_mod]
        _ = H % (q * d) := by rw [hadd]
    · intro a ha b hb hab
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp ha).1 with ⟨_, haX⟩
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hb).1 with ⟨_, hbX⟩
      have hqa_eq : q * a = q * b := by omega
      exact Nat.eq_of_mul_eq_mul_left hq1 hqa_eq
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huI, humod, hDu⟩
      rcases Finset.mem_Ioo.mp huI with ⟨hu_lo, hu_hi⟩
      have hqd_dvd : q * d ∣ H - u := (Nat.modEq_iff_dvd' hu_hi.le).mp humod
      have hq_dvd : q ∣ H - u := dvd_trans (dvd_mul_right q d) hqd_dvd
      set h := (H - u) / q
      have hqh : q * h = H - u := Nat.mul_div_cancel' hq_dvd
      have hdh : d ∣ h := by
        rcases hqd_dvd with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hq1
        calc q * h = H - u := hqh
          _ = q * d * m := hm
          _ = q * (d * m) := by ring
      have hhpos : 0 < h := by
        by_contra h0
        have hz : h = 0 := Nat.eq_zero_of_not_pos h0
        rw [hz, mul_zero] at hqh; omega
      have hhH : h < H := by
        have : h ≤ q * h := Nat.le_mul_of_pos_left h hq1
        omega
      refine ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hhpos, hhH⟩, by omega⟩,
        hdh, by rw [hqh]; convert hDu using 1; omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hSB_rew]
  have hinner_bd : ∀ q ∈ Finset.Icc 1 (W ^ 4), ∀ d ∈ Zset, ∀ D ∈ Dset,
      |∑ u ∈ (Finset.Ioo (H - X) H).filter (fun u => u % (q * d) = H % (q * d) ∧ (∏ p ∈ D, p) ∣ u),
        g u| ≤ C_ap * ((H : ℝ) + 1) ^ ((78 : ℝ) / 100) := by
    intro q hq d hd D hD
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqW : q ≤ W ^ 4 := (Finset.mem_Icc.mp hq).2
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hdW : d ≤ W := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    have hDQ : D ⊆ Q := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
    have hDcard : D.card ≤ 2 * r := (Finset.mem_filter.mp hD).2
    set M₁ := q * d
    set M₂ := ∏ p ∈ D, p
    have hM₁ : 1 ≤ M₁ := Nat.mul_pos hq1 hd1
    have hM₂ : 1 ≤ M₂ := Finset.prod_pos fun p hp => (hQprime p (hDQ hp)).pos
    by_cases hg : Nat.gcd M₁ M₂ ∣ H
    · obtain ⟨c, hc⟩ := crt_mod_zero_iff hM₁ hM₂ hg
      have hfilt : (Finset.Ioo (H - X) H).filter (fun u => u % M₁ = H % M₁ ∧ M₂ ∣ u) =
          (Finset.Ioo (H - X) H).filter (fun u => u % (Nat.lcm M₁ M₂) = c % (Nat.lcm M₁ M₂)) := by
        ext u; simp only [Finset.mem_filter]; rw [hc u]
      rw [hfilt]
      have hlcm1 : 1 ≤ Nat.lcm M₁ M₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      have hraw := hap (Nat.lcm M₁ M₂) c hlcm1
      have hM₂_le : (M₂ : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := by
        have hp_le : ∀ p ∈ D, (p : ℝ) ≤ Real.exp (L ^ ((1 : ℝ) / 2)) := fun p hp =>
          le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp (hQsub (hDQ hp))).1).2)
            (Nat.floor_le (by positivity))
        calc (M₂ : ℝ) = ∏ p ∈ D, (p : ℝ) := by simp [M₂]
          _ ≤ ∏ _p ∈ D, Real.exp (L ^ ((1 : ℝ) / 2)) :=
              prod_le_prod_nonneg (fun _ _ => Nat.cast_nonneg _) hp_le
          _ = (Real.exp (L ^ ((1 : ℝ) / 2))) ^ D.card := by simp
          _ = Real.exp ((D.card : ℝ) * L ^ ((1 : ℝ) / 2)) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (2 * (r : ℝ) * L ^ ((1 : ℝ) / 2)) := by
              apply Real.exp_le_exp.mpr
              have hDc : (D.card : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hDcard
              nlinarith [Real.rpow_nonneg hLpos.le ((1 : ℝ) / 2)]
          _ ≤ Real.exp (L / 100) := Real.exp_le_exp.mpr hprod_exp
          _ = (H : ℝ) ^ ((1 : ℝ) / 100) := by rw [Real.rpow_def_of_pos hHpos]; congr 1; ring
      have hW_le : (W : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := Nat.floor_le (by positivity)
      have hlcm_le : (Nat.lcm M₁ M₂ : ℝ) ≤ ((H : ℝ) + 1) ^ ((6 : ℝ) / 100) := by
        have hlcm_nat : Nat.lcm M₁ M₂ ≤ M₁ * M₂ :=
          Nat.le_of_dvd (Nat.mul_pos hM₁ hM₂) (Nat.lcm_dvd (dvd_mul_right M₁ M₂) (dvd_mul_left M₂ M₁))
        calc (Nat.lcm M₁ M₂ : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by exact_mod_cast hlcm_nat
          _ = (q : ℝ) * (d : ℝ) * (M₂ : ℝ) := by push_cast [M₁]; rfl
          _ ≤ (W : ℝ) ^ 4 * (W : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 100) := by
              have hq' : (q : ℝ) ≤ (W : ℝ) ^ 4 := by exact_mod_cast hqW
              have hd' : (d : ℝ) ≤ (W : ℝ) := by exact_mod_cast hdW
              gcongr
          _ ≤ ((H : ℝ) ^ ((1 : ℝ) / 100)) ^ 4 * (H : ℝ) ^ ((1 : ℝ) / 100) * (H : ℝ) ^ ((1 : ℝ) / 100) := by
              gcongr
          _ = (H : ℝ) ^ ((6 : ℝ) / 100) := by
              rw [← Real.rpow_natCast ((H : ℝ) ^ ((1 : ℝ) / 100)) 4, ← Real.rpow_mul hHpos.le,
                ← Real.rpow_add hHpos, ← Real.rpow_add hHpos]
              congr 1; norm_num
          _ ≤ ((H : ℝ) + 1) ^ ((6 : ℝ) / 100) := Real.rpow_le_rpow hHpos.le (by linarith) (by norm_num)
      have hpow_le : (Nat.lcm M₁ M₂ : ℝ) ^ ((2 : ℝ) / 1000) ≤ ((H : ℝ) + 1) ^ ((1 : ℝ) / 100) := by
        calc (Nat.lcm M₁ M₂ : ℝ) ^ ((2 : ℝ) / 1000)
            ≤ (((H : ℝ) + 1) ^ ((6 : ℝ) / 100)) ^ ((2 : ℝ) / 1000) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hlcm_le (by norm_num)
          _ = ((H : ℝ) + 1) ^ ((12 : ℝ) / 100000) := by rw [← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ ((H : ℝ) + 1) ^ ((1 : ℝ) / 100) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      calc |∑ u ∈ (Finset.Ioo (H - X) H).filter (fun u => u % (Nat.lcm M₁ M₂) = c % (Nat.lcm M₁ M₂)),
              g u|
          ≤ C_ap * (Nat.lcm M₁ M₂ : ℝ) ^ ((2 : ℝ) / 1000) * ((H : ℝ) + 1) ^ ((77 : ℝ) / 100) := hraw
        _ ≤ C_ap * ((H : ℝ) + 1) ^ ((1 : ℝ) / 100) * ((H : ℝ) + 1) ^ ((77 : ℝ) / 100) := by gcongr
        _ = C_ap * ((H : ℝ) + 1) ^ ((78 : ℝ) / 100) := by
            rw [mul_assoc, ← Real.rpow_add (by positivity)]; congr 2; norm_num
    · have hemp : (Finset.Ioo (H - X) H).filter (fun u => u % M₁ = H % M₁ ∧ M₂ ∣ u) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u _ ⟨hu1, hu2⟩
        have hg1 : Nat.gcd M₁ M₂ ∣ M₁ := Nat.gcd_dvd_left M₁ M₂
        have hg2 : Nat.gcd M₁ M₂ ∣ M₂ := Nat.gcd_dvd_right M₁ M₂
        have hgu : Nat.gcd M₁ M₂ ∣ u := dvd_trans hg2 hu2
        have hmod0 : H % (Nat.gcd M₁ M₂) = 0 := by
          have := Nat.ModEq.of_dvd hg1 hu1
          rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hgu] at this
          exact this.symm
        exact hg (Nat.dvd_of_mod_eq_zero hmod0)
      rw [hemp, Finset.sum_empty, abs_zero]
      positivity
  have hDset_card : (Dset.card : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := by
    have hcard_nat : Dset.card ≤ (2 * r + 1) * (Q.card + 1) ^ (2 * r) := by
      have h1 : Dset ⊆ (Finset.range (2 * r + 1)).biUnion (fun j => Q.powersetCard j) := by
        intro D hD
        rcases Finset.mem_filter.mp hD with ⟨hDp, hDc⟩
        exact Finset.mem_biUnion.mpr ⟨D.card, Finset.mem_range.mpr (by omega),
          Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hDp, rfl⟩⟩
      calc Dset.card ≤ ((Finset.range (2 * r + 1)).biUnion (fun j => Q.powersetCard j)).card :=
            Finset.card_le_card h1
        _ ≤ ∑ j ∈ Finset.range (2 * r + 1), (Q.powersetCard j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.range (2 * r + 1), (Q.card + 1) ^ (2 * r) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Finset.card_powersetCard]
            calc Q.card.choose j ≤ Q.card ^ j := Nat.choose_le_pow _ _
              _ ≤ (Q.card + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ _) _
              _ ≤ (Q.card + 1) ^ (2 * r) := Nat.pow_le_pow_right (by omega) (by have := Finset.mem_range.mp hj; omega)
        _ = (2 * r + 1) * (Q.card + 1) ^ (2 * r) := by simp
    have hQ_le : (Q.card : ℝ) ≤ Real.exp (L ^ ((1 : ℝ) / 2)) := by
      have h1 : Q.card ≤ ⌊Real.exp (L ^ ((1 : ℝ) / 2))⌋₊ := by
        calc Q.card ≤ ((Finset.Icc 2 ⌊Real.exp (L ^ ((1 : ℝ) / 2))⌋₊).filter Nat.Prime).card :=
              Finset.card_le_card hQsub
          _ ≤ (Finset.Icc 2 ⌊Real.exp (L ^ ((1 : ℝ) / 2))⌋₊).card := Finset.card_filter_le _ _
          _ ≤ ⌊Real.exp (L ^ ((1 : ℝ) / 2))⌋₊ := by simp
      exact (Nat.cast_le (α := ℝ).mpr h1).trans (Nat.floor_le (by positivity))
    calc (Dset.card : ℝ)
        ≤ ((2 * r + 1 : ℕ) : ℝ) * ((Q.card : ℝ) + 1) ^ (2 * r) := by exact_mod_cast hcard_nat
      _ ≤ ((2 * r + 1 : ℕ) : ℝ) * (Real.exp (L ^ ((1 : ℝ) / 2)) + 1) ^ (2 * r) := by gcongr
      _ ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := hQcnt_exp
  have hW_le : (W : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := Nat.floor_le (by positivity)
  have hZcard : (Zset.card : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := by
    have h1 : Zset.card ≤ W := (Finset.card_filter_le _ _).trans_eq (by simp)
    exact (Nat.cast_le (α := ℝ).mpr h1).trans hW_le
  have hqcard : ((Finset.Icc 1 (W ^ 4)).card : ℝ) ≤ (H : ℝ) ^ ((4 : ℝ) / 100) := by
    have h1 : (Finset.Icc 1 (W ^ 4)).card = W ^ 4 := by simp
    rw [h1, Nat.cast_pow]
    calc (W : ℝ) ^ 4 ≤ ((H : ℝ) ^ ((1 : ℝ) / 100)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hW_le 4
      _ = (H : ℝ) ^ ((4 : ℝ) / 100) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hHpos.le]; norm_num
  have hH1_78 : ((H : ℝ) + 1) ^ ((78 : ℝ) / 100) ≤ 2 * (H : ℝ) ^ ((78 : ℝ) / 100) := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
    have hle : (H : ℝ) + 1 ≤ 2 * (H : ℝ) := by linarith
    calc ((H : ℝ) + 1) ^ ((78 : ℝ) / 100)
        ≤ (2 * (H : ℝ)) ^ ((78 : ℝ) / 100) := Real.rpow_le_rpow (by positivity) hle (by norm_num)
      _ = (2 : ℝ) ^ ((78 : ℝ) / 100) * (H : ℝ) ^ ((78 : ℝ) / 100) :=
          Real.mul_rpow (by norm_num) hHpos.le
      _ ≤ 2 * (H : ℝ) ^ ((78 : ℝ) / 100) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (78 : ℝ) / 100 ≤ 1)
  calc |∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
          ∑ d ∈ Zset, (ArithmeticFunction.moebius d : ℝ) *
            ∑ D ∈ Dset, (-1 : ℝ) ^ D.card *
              ∑ u ∈ (Finset.Ioo (H - X) H).filter (fun u => u % (q * d) = H % (q * d) ∧ (∏ p ∈ D, p) ∣ u),
                g u|
      ≤ ∑ q ∈ Finset.Icc 1 (W ^ 4), L *
          ∑ d ∈ Zset, (1 : ℝ) *
            ∑ D ∈ Dset, (1 : ℝ) * (C_ap * ((H : ℝ) + 1) ^ ((78 : ℝ) / 100)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
        rw [abs_mul]
        refine mul_le_mul (ha_bd q hq) ?_ (abs_nonneg _) hLpos.le
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
        rw [abs_mul]
        refine mul_le_mul (abs_moebius_real_le_one d) ?_ (abs_nonneg _) (by norm_num)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun D hD => ?_)
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow]
        exact mul_le_mul_of_nonneg_left (hinner_bd q hq d hd D hD) (by norm_num)
    _ = ((Finset.Icc 1 (W ^ 4)).card : ℝ) * L * (Zset.card : ℝ) * (Dset.card : ℝ) *
          (C_ap * ((H : ℝ) + 1) ^ ((78 : ℝ) / 100)) := by
        simp only [one_mul, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (H : ℝ) ^ ((4 : ℝ) / 100) * L * (H : ℝ) ^ ((1 : ℝ) / 100) * (H : ℝ) ^ ((1 : ℝ) / 100) *
          (C_ap * (2 * (H : ℝ) ^ ((78 : ℝ) / 100))) := by gcongr
    _ = 2 * C_ap * L * (H : ℝ) ^ ((84 : ℝ) / 100) := by
        have hmul : (H : ℝ) ^ ((4 : ℝ) / 100) * (H : ℝ) ^ ((1 : ℝ) / 100) * (H : ℝ) ^ ((1 : ℝ) / 100) *
            (H : ℝ) ^ ((78 : ℝ) / 100) = (H : ℝ) ^ ((84 : ℝ) / 100) := by
          rw [← Real.rpow_add hHpos, ← Real.rpow_add hHpos, ← Real.rpow_add hHpos]; congr 1; norm_num
        calc (H : ℝ) ^ ((4 : ℝ) / 100) * L * (H : ℝ) ^ ((1 : ℝ) / 100) * (H : ℝ) ^ ((1 : ℝ) / 100) *
              (C_ap * (2 * (H : ℝ) ^ ((78 : ℝ) / 100)))
            = 2 * C_ap * L * ((H : ℝ) ^ ((4 : ℝ) / 100) * (H : ℝ) ^ ((1 : ℝ) / 100) * (H : ℝ) ^ ((1 : ℝ) / 100) *
                (H : ℝ) ^ ((78 : ℝ) / 100)) := by ring
          _ = 2 * C_ap * L * (H : ℝ) ^ ((84 : ℝ) / 100) := by rw [hmul]
    _ ≤ 2 * C_ap * (H : ℝ) / L ^ A := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos A)]
        have hLmul : L * L ^ A = L ^ (A + 1) := by rw [Real.rpow_add hLpos, Real.rpow_one]; ring
        have hHmul : (H : ℝ) ^ ((15 : ℝ) / 100) * (H : ℝ) ^ ((84 : ℝ) / 100) ≤ (H : ℝ) := by
          rw [← Real.rpow_add hHpos]
          calc (H : ℝ) ^ ((15 : ℝ) / 100 + (84 : ℝ) / 100)
              ≤ (H : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ H)) (by norm_num)
            _ = (H : ℝ) := Real.rpow_one _
        calc 2 * C_ap * L * (H : ℝ) ^ ((84 : ℝ) / 100) * L ^ A
            = 2 * C_ap * (L * L ^ A) * (H : ℝ) ^ ((84 : ℝ) / 100) := by ring
          _ = 2 * C_ap * L ^ (A + 1) * (H : ℝ) ^ ((84 : ℝ) / 100) := by rw [hLmul]
          _ ≤ 2 * C_ap * (H : ℝ) ^ ((15 : ℝ) / 100) * (H : ℝ) ^ ((84 : ℝ) / 100) := by gcongr
          _ = 2 * C_ap * ((H : ℝ) ^ ((15 : ℝ) / 100) * (H : ℝ) ^ ((84 : ℝ) / 100)) := by ring
          _ ≤ 2 * C_ap * (H : ℝ) := by gcongr

/- Combine smooth truncation, the even sieve and the progression estimate
before summing over the prime sets that describe a pattern. -/
set_option maxHeartbeats 4000000 in
lemma reflected_typeI_avoid_Q_bound (C_ap : ℝ) (hCap1 : 1 ≤ C_ap) (k : ℕ) (hk : 1 ≤ k)
    (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ (H X : ℕ), H₀ ≤ H → X ≤ H →
      let L := Real.log (H : ℝ)
      let z := Real.exp (L ^ ((3 : ℝ) / 4))
      let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
      ∀ (g : ℕ → ℝ), (∀ u, |g u| ≤ (tauK k u : ℝ)) → APBound C_ap H X g → ∀ (Q : Finset ℕ),
      Q ⊆ (Finset.Icc 2 ⌊Real.exp (L ^ ((1 : ℝ) / 2))⌋₊).filter Nat.Prime →
      ∀ (a : ℕ → ℝ), (∀ q ∈ Finset.Icc 1 (W ^ 4), |a q| ≤ L) →
        |∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
          ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
            (h = 1 ∨ z < (h.minFac : ℝ)) ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
            g (H - q * h)| ≤
          C * (H : ℝ) / L ^ A := by
  classical
  set E_tau : ℕ := 81 + k ^ 4
  set A_rk : ℝ := 2 * A + (E_tau : ℝ) + 4
  obtain ⟨C_rk, hCrk_pos, H₀_rk, hH₀_rk4, hrk⟩ := rankin_smooth_tail_bound A_rk (by positivity)
  set K_r : ℝ := 2 * A + (E_tau : ℝ) + 120
  obtain ⟨H₀_ev, hH₀_ev16, hEv⟩ := eventually_typeI_thresholds K_r A (by dsimp only [K_r]; linarith) hA
  set H₀ : ℕ := max H₀_rk H₀_ev
  set C_tot : ℝ := 2 * Real.sqrt (C_rk * (2 : ℝ) ^ E_tau) + Real.sqrt (3 * (2 : ℝ) ^ E_tau) + 2 * C_ap
  refine ⟨C_tot, by positivity, H₀, le_trans (by norm_num) (le_trans hH₀_ev16 (le_max_right _ _)),
    fun H X hH hXH => ?_⟩
  intro L z W g hg hap Q hQsub a ha_bd
  have hHrk : H₀_rk ≤ H := le_trans (le_max_left _ _) hH
  have hHev : H₀_ev ≤ H := le_trans (le_max_right _ _) hH
  have hH16 : 16 ≤ H := le_trans hH₀_ev16 hHev
  obtain ⟨hL16, hprod_exp, hQcnt_exp, hLA1⟩ := hEv H hHev
  set r : ℕ := max 2 ⌈K_r * (Real.log L + 30) + 1⌉₊
  have hr1 : 1 ≤ r := le_trans (by norm_num) (le_max_left _ _)
  have hr_ge : K_r * (Real.log L + 30) ≤ ((r - 1 : ℕ) : ℝ) := by
    have h1 : K_r * (Real.log L + 30) + 1 ≤ (r : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 ⌈K_r * (Real.log L + 30) + 1⌉₊)
    rw [Nat.cast_sub hr1, Nat.cast_one]; linarith
  have hA_err := typeI_stepA_smooth_trunc_err hk hH16 hXH hL16 hCrk_pos g hg Q a ha_bd (hrk H hHrk)
  have hB_err := typeI_stepB_bonferroni_err hk hH16 hXH hA hL16 hr1 hr_ge g hg Q hQsub a ha_bd
  have hC_err := typeI_stepC_main_ap_bound hH16 hXH hL16 hCap1 hprod_exp hQcnt_exp hLA1
    g Q hQsub a ha_bd hap
  dsimp only at hA_err hB_err hC_err
  set S_orig := ∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
    ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
      (h = 1 ∨ z < (h.minFac : ℝ)) ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
      g (H - q * h)
  set mobTr : ℕ → ℝ := fun h =>
    ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d ∣ h ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ z),
      (ArithmeticFunction.moebius d : ℝ)
  set bonf : ℕ → ℝ := fun u =>
    ∑ D ∈ Q.powerset.filter (fun D => D.card ≤ 2 * r),
      (-1 : ℝ) ^ D.card * (if (∏ p ∈ D, p) ∣ u then (1 : ℝ) else 0)
  set S_A := ∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
    ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (∀ p ∈ Q, ¬ p ∣ (H - q * h))),
      mobTr h * g (H - q * h)
  set S_B := ∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
    ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X),
      mobTr h * bonf (H - q * h) * g (H - q * h)
  have htri : |S_orig| ≤ |S_orig - S_A| + |S_A - S_B| + |S_B| := by
    have h1 := abs_add_le (S_orig - S_A) (S_A - S_B)
    have h2 := abs_add_le (S_orig - S_B) S_B
    have heq1 : (S_orig - S_A) + (S_A - S_B) = S_orig - S_B := by ring
    have heq2 : (S_orig - S_B) + S_B = S_orig := by ring
    rw [heq1] at h1; rw [heq2] at h2; linarith
  calc |S_orig|
      ≤ 2 * Real.sqrt (C_rk * (2 : ℝ) ^ E_tau) * (H : ℝ) / L ^ A +
          Real.sqrt (3 * (2 : ℝ) ^ E_tau) * (H : ℝ) / L ^ A +
          2 * C_ap * (H : ℝ) / L ^ A := by linarith [htri, hA_err, hB_err, hC_err]
    _ = C_tot * (H : ℝ) / L ^ A := by simp only [C_tot]; ring

set_option maxHeartbeats 4000000 in
lemma reflected_typeI_bound (C_ap : ℝ) (hCap1 : 1 ≤ C_ap) (k K : ℕ) (hk : 1 ≤ k) (hK : 1 ≤ K)
    (ε A : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ (H X : ℕ), H₀ ≤ H → X ≤ H →
      let L := Real.log (H : ℝ)
      let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
      let z := Real.exp (L ^ ((3 : ℝ) / 4))
      let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
      ∀ (g : ℕ → ℝ), (∀ u, |g u| ≤ (tauK k u : ℝ)) → APBound C_ap H X g → ∀ (J : Finset ℕ), J ∈ (Finset.range B).powersetCard (3 * K) →
      ∀ (a : ℕ → ℝ), (∀ q ∈ Finset.Icc 1 (W ^ 4), |a q| ≤ L) →
        |∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
          ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
            (h = 1 ∨ z < (h.minFac : ℝ)) ∧ patBlock ε H J (H - q * h)),
            g (H - q * h)| ≤
          C * (H : ℝ) / L ^ A := by
  classical
  obtain ⟨C₀, hC₀pos, H₀, hH₀4, hbd⟩ := reflected_typeI_avoid_Q_bound C_ap hCap1 k hk A hA
  refine ⟨(2 : ℝ) ^ (3 * K) * C₀, by positivity, H₀, hH₀4, fun H X hH hXH => ?_⟩
  intro L B z W g hg hap J hJmem a ha_bd
  rcases Finset.mem_powersetCard.mp hJmem with ⟨hJsub, hJcard⟩
  have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le (le_trans hH₀4 hH)
  have hLpos : (0 : ℝ) < L := by linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hprPj_sub : ∀ j < B, prPj ε H j ⊆ (Finset.Icc 2 ⌊Real.exp (L ^ ((1 : ℝ) / 2))⌋₊).filter Nat.Prime := by
    intro j hjB p hp
    rcases Finset.mem_filter.mp hp with ⟨hIoc, hpr, _⟩
    have hp_le : (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) :=
      (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).2
    have hpow : (2 : ℝ) * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ B := by
      have : j + 1 ≤ B := hjB
      calc (2 : ℝ) * (2 : ℝ) ^ j = (2 : ℝ) ^ (j + 1) := by rw [pow_succ, mul_comm]
        _ ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) this
    have h2B : (2 : ℝ) ^ B ≤ L ^ (1 / 2 - ε / 4) := by
      have hB : (B : ℝ) ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 :=
        Nat.floor_le (div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL.le)) hlog2.le)
      have hlog : (B : ℝ) * Real.log 2 ≤ (1 / 2 - ε / 4) * Real.log L := (le_div_iff₀ hlog2).mp hB
      calc (2 : ℝ) ^ B = Real.exp ((B : ℝ) * Real.log 2) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        _ ≤ Real.exp ((1 / 2 - ε / 4) * Real.log L) := Real.exp_le_exp.mpr hlog
        _ = L ^ (1 / 2 - ε / 4) := by rw [Real.rpow_def_of_pos hLpos, mul_comm]
    have hupper : Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ≤ Real.exp (L ^ ((1 : ℝ) / 2)) := by
      apply Real.exp_le_exp.mpr
      calc 2 * ((2 : ℝ) ^ j * L ^ (ε / 8)) = (2 * (2 : ℝ) ^ j) * L ^ (ε / 8) := by ring
        _ ≤ (2 : ℝ) ^ B * L ^ (ε / 8) := by gcongr
        _ ≤ L ^ (1 / 2 - ε / 4) * L ^ (ε / 8) := by gcongr
        _ = L ^ (1 / 2 - ε / 8) := by rw [← Real.rpow_add hLpos]; congr 1; ring
        _ ≤ L ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, Nat.le_floor (hp_le.trans hupper)⟩, hpr⟩
  set Q_T : Finset ℕ → Finset ℕ := fun T => (((Finset.range (J.max' hJne)) \ J) ∪ T).biUnion (prPj ε H)
  have hrew : ∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
      ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
        (h = 1 ∨ z < (h.minFac : ℝ)) ∧ patBlock ε H J (H - q * h)),
        g (H - q * h) =
      ∑ T ∈ J.powerset, (-1 : ℝ) ^ T.card *
        ∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
          ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
            (h = 1 ∨ z < (h.minFac : ℝ)) ∧ (∀ p ∈ Q_T T, ¬ p ∣ (H - q * h))),
            g (H - q * h) := by
    have hq_rew : ∀ q ∈ Finset.Icc 1 (W ^ 4),
        a q * ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
          (h = 1 ∨ z < (h.minFac : ℝ)) ∧ patBlock ε H J (H - q * h)),
          g (H - q * h) =
        ∑ T ∈ J.powerset, (-1 : ℝ) ^ T.card * (a q *
          ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
            (h = 1 ∨ z < (h.minFac : ℝ)) ∧ (∀ p ∈ Q_T T, ¬ p ∣ (H - q * h))),
            g (H - q * h)) := by
      intro q _
      have h1 : ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
          (h = 1 ∨ z < (h.minFac : ℝ)) ∧ patBlock ε H J (H - q * h)),
          g (H - q * h) =
          ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (h = 1 ∨ z < (h.minFac : ℝ))),
            (if patBlock ε H J (H - q * h) then (1 : ℝ) else 0) * g (H - q * h) := by
        have hfilt : ((Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (h = 1 ∨ z < (h.minFac : ℝ)))).filter
            (fun h => patBlock ε H J (H - q * h)) =
            (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (h = 1 ∨ z < (h.minFac : ℝ)) ∧
              patBlock ε H J (H - q * h)) := by
          ext h; simp only [Finset.mem_filter]; tauto
        conv_lhs => rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun h _ => by split_ifs <;> ring
      rw [h1]
      have h2 : ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (h = 1 ∨ z < (h.minFac : ℝ))),
            (if patBlock ε H J (H - q * h) then (1 : ℝ) else 0) * g (H - q * h) =
          ∑ T ∈ J.powerset, (-1 : ℝ) ^ T.card *
            ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (h = 1 ∨ z < (h.minFac : ℝ)) ∧
              (∀ p ∈ Q_T T, ¬ p ∣ (H - q * h))),
              g (H - q * h) := by
        have hpt : ∀ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (h = 1 ∨ z < (h.minFac : ℝ))),
            (if patBlock ε H J (H - q * h) then (1 : ℝ) else 0) * g (H - q * h) =
            ∑ T ∈ J.powerset, (-1 : ℝ) ^ T.card *
              ((if ∀ p ∈ Q_T T, ¬ p ∣ (H - q * h) then (1 : ℝ) else 0) * g (H - q * h)) := by
          intro h _
          rw [patBlock_indicator_inclusion_exclusion ε H J (H - q * h) hJsub hJne, Finset.sum_mul]
          refine Finset.sum_congr rfl fun T _ => by ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        have hfilt : ((Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (h = 1 ∨ z < (h.minFac : ℝ)))).filter
            (fun h => ∀ p ∈ Q_T T, ¬ p ∣ (H - q * h)) =
            (Finset.Ioo 0 H).filter (fun h => q * h < X ∧ (h = 1 ∨ z < (h.minFac : ℝ)) ∧
              (∀ p ∈ Q_T T, ¬ p ∣ (H - q * h))) := by
          ext h; simp only [Finset.mem_filter]; tauto
        conv_rhs => rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun h _ => by split_ifs <;> ring
      rw [h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => by ring
    rw [Finset.sum_congr rfl hq_rew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => by rw [← Finset.mul_sum]
  rw [hrew]
  calc |∑ T ∈ J.powerset, (-1 : ℝ) ^ T.card *
          ∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
            ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
              (h = 1 ∨ z < (h.minFac : ℝ)) ∧ (∀ p ∈ Q_T T, ¬ p ∣ (H - q * h))),
              g (H - q * h)|
      ≤ ∑ T ∈ J.powerset, C₀ * (H : ℝ) / L ^ A := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T hT => ?_)
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        refine hbd H X hH hXH g hg hap (Q_T T) ?_ a ha_bd
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
        have hjB : j < B := by
          rcases Finset.mem_union.mp hj with hjA | hjT
          · have hjlt : j < J.max' hJne := Finset.mem_range.mp (Finset.mem_sdiff.mp hjA).1
            have hjmB : J.max' hJne < B := Finset.mem_range.mp (hJsub (Finset.max'_mem J hJne))
            omega
          · exact Finset.mem_range.mp (hJsub (Finset.mem_powerset.mp hT hjT))
        exact hprPj_sub j hjB hpj
    _ = ((J.powerset.card : ℕ) : ℝ) * (C₀ * (H : ℝ) / L ^ A) := by simp
    _ = (2 : ℝ) ^ (3 * K) * C₀ * (H : ℝ) / L ^ A := by
        rw [Finset.card_powerset, hJcard, Nat.cast_pow, Nat.cast_ofNat]; ring

end ShiftedPrimeWindow
