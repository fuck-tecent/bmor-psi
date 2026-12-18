import Mathlib
import Conjectures.MathEncyclopedia.ArtinConstantNonpower.HooleyCommon
import Conjectures.MathEncyclopedia.ArtinConstantNonpower.Hooley1Kummer

/-!
# Worker 2: The Three Hooley Prime-Tail Bands (Medium, Narrow, Huge)

Proves `hooley_tails_o_pi`:
For any canonical non-square `a : ℤ` (`1 < |a|`) and any `ε > 0`, eventually for all large `X`:
  `# {p ∈ primesIcc X | ∃ q prime, hooleyCutoff X < q ∧ offender a q p} ≤ ε * (primesIcc X).card`.

Splits into:
1. Medium band `hooleyCutoff X < q ≤ √X / (log X)^3`: via `Beal55SplitHyp` + `kummer_field_exists`
2. Narrow band `√X / (log X)^3 < q ≤ √X * (log X)^2`: via `MV73Hyp` (adapted from `Beal55MiddleLoss`)
3. Huge band `√X * (log X)^2 < q`: via `FiHugeHyp` (`FiSingleBaseArtinAssembly.2.1`)
-/

namespace ArtinHooleyArtinConstantNonpower

open Finset Real Filter
open scoped BigOperators Classical

/-! ## Helper: `primesIcc X` cardinality lower bound via Chebyshev -/

lemma mem_primesIcc {X p : ℕ} : p ∈ primesIcc X ↔ (2 ≤ p ∧ p ≤ X) ∧ p.Prime := by
  unfold primesIcc
  simp [Finset.mem_Icc]

lemma primesIcc_eq_primesLE (X : ℕ) : primesIcc X = Nat.primesLE X := by
  ext p
  rw [mem_primesIcc, Nat.mem_primesLE]
  exact ⟨fun ⟨⟨_, h2⟩, hp⟩ => ⟨h2, hp⟩, fun ⟨h2, hp⟩ => ⟨⟨hp.two_le, h2⟩, hp⟩⟩

lemma primesIcc_card_eq_primeCounting (X : ℕ) :
    (primesIcc X).card = X.primeCounting := by
  rw [primesIcc_eq_primesLE, Nat.primesLE_card_eq_primeCounting]

lemma chebyshev_primesIcc_lower {X : ℕ} (hX : 4 ≤ X) :
    (X : ℝ) * Real.log 2 ≤ ((primesIcc X).card : ℝ) * Real.log X := by
  rw [primesIcc_card_eq_primeCounting]
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hpi := Chebyshev.pi_ge_of_four_le hX
  have := (div_le_iff₀ hlog).mp hpi
  linarith

lemma tendsto_log_nat_atTop : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma tendsto_hooleyCutoff_atTop : Tendsto hooleyCutoff atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (tendsto_log_nat_atTop.eventually (eventually_ge_atTop (6 * (b : ℝ))))
  refine ⟨N, fun X hX => ?_⟩
  unfold hooleyCutoff
  exact Nat.le_floor (by linarith [hN X hX])

/-! ## Band 1: Medium Tail `hooleyCutoff X < q ≤ √X / (log X)^3` -/

/-- Telescoping bound `∑_{n ∈ Ioc A B} 1 / (n * (n - 1)) ≤ 1 / A`. -/
lemma sum_Ioc_inv_mul_pred_le {A B : ℕ} (hA : 1 ≤ A) :
    (∑ n ∈ Finset.Ioc A B, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) ≤ 1 / (A : ℝ) := by
  by_cases hAB : B ≤ A
  · simp [Finset.Ioc_eq_empty (not_lt.mpr hAB)]
  · push Not at hAB
    have htele : ∀ k : ℕ,
        (∑ n ∈ Finset.Ioc A (A + k), (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) =
          1 / (A : ℝ) - 1 / ((A + k : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hIoc : Finset.Ioc A (A + (k + 1)) = insert (A + k + 1) (Finset.Ioc A (A + k)) := by
          ext n
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          omega
        have hnotmem : A + k + 1 ∉ Finset.Ioc A (A + k) := by
          simp only [Finset.mem_Ioc]; omega
        rw [hIoc, Finset.sum_insert hnotmem, ih]
        have h1 : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
        have h2 : (0 : ℝ) < (A : ℝ) + k := by positivity
        have h3 : (0 : ℝ) < (A : ℝ) + k + 1 := by positivity
        push_cast
        have hne1 : (A : ℝ) ≠ 0 := h1.ne'
        have hne2 : (A : ℝ) + k ≠ 0 := h2.ne'
        have hne3 : (A : ℝ) + k + 1 ≠ 0 := h3.ne'
        have hne4 : (A : ℝ) + (k + 1) ≠ 0 := by linarith
        have hne5 : (A : ℝ) + k + 1 - 1 ≠ 0 := by linarith
        field_simp
        ring
    have hB : B = A + (B - A) := by omega
    rw [hB, htele (B - A)]
    have : 0 ≤ (1 : ℝ) / ((A + (B - A) : ℕ) : ℝ) := by positivity
    linarith

lemma kummerDeg_prime_large {m q : ℕ} {u : ℤ} (hm1 : 1 ≤ m) (hq : q.Prime) (hq2 : 2 < q) (hqm : m < q) :
    kummerDeg m u q = q * (q - 1) := by
  unfold kummerDeg
  have h2ndvd : ¬ 2 ∣ q := by
    intro h2
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2
    omega
  have hgcd : Nat.gcd q m = 1 :=
    hq.coprime_iff_not_dvd.mpr fun hqm_dvd =>
      absurd (Nat.le_of_dvd (by omega) hqm_dvd) (not_le.mpr hqm)
  simp only [h2ndvd, false_and, and_false, ↓reduceIte, hgcd, Nat.div_one, Nat.totient_prime hq]
  ring

lemma medium_tail_bound (hSplit : Beal55SplitHyp)
    {a b u : ℤ} {m : ℕ}
    (ha : 1 < |a|) (hnsq : ¬ IsSquare a)
    (hm1 : 1 ≤ m) (hmodd : Odd m) (hab : a = b ^ m)
    (hb : ∀ q : ℕ, q.Prime → Odd q → ∀ v : ℤ, b ≠ v ^ q)
    (hu_sqf : Squarefree u) (hau : ∃ c : ℤ, a = u * c ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      (((primesIcc X).filter (fun p =>
          ∃ q : ℕ, q.Prime ∧ hooleyCutoff X < q ∧ (q : ℝ) ≤ Real.sqrt X / (Real.log X) ^ 3 ∧
            offender a q p)).card : ℝ) ≤ ε * ((primesIcc X).card : ℝ) := by
  classical
  obtain ⟨C, hC, hCheb⟩ := hSplit
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcut := tendsto_hooleyCutoff_atTop
  have hlog := tendsto_log_nat_atTop
  -- Choose X large enough so:
  -- 100 ≤ X, max 7 (max m a.natAbs) ≤ hooleyCutoff X,
  -- 2 / ε ≤ hooleyCutoff X, 2 * log |a| ≤ log X, 12 * C / (ε * log 2) ≤ log X
  filter_upwards [
    eventually_ge_atTop 100,
    hcut.eventually (eventually_ge_atTop (max 7 (max m a.natAbs))),
    hcut.eventually (eventually_ge_atTop ⌈2 / ε⌉₊),
    hlog.eventually (eventually_ge_atTop (max 2 (2 * Real.log (a.natAbs : ℝ)))),
    hlog.eventually (eventually_ge_atTop (14 * C / (ε * Real.log 2)))
  ] with X hX100 hcut_big hcut_eps hlog_a hlog_C
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hl2 : 2 ≤ Real.log (X : ℝ) := (le_max_left _ _).trans hlog_a
  have hlpos : 0 < Real.log (X : ℝ) := by linarith
  have hla : 2 * Real.log (a.natAbs : ℝ) ≤ Real.log (X : ℝ) := (le_max_right _ _).trans hlog_a
  let M : ℕ := ⌊Real.sqrt X / (Real.log X) ^ 3⌋₊
  let Q : Finset ℕ := (Finset.Ioc (hooleyCutoff X) M).filter Nat.Prime
  -- Containment into biUnion over q ∈ Q
  have hsub :
      (primesIcc X).filter (fun p =>
          ∃ q : ℕ, q.Prime ∧ hooleyCutoff X < q ∧ (q : ℝ) ≤ Real.sqrt X / (Real.log X) ^ 3 ∧
            offender a q p) ⊆
        Q.biUnion (fun q => (primesIcc X).filter (offender a q)) := by
    intro p hp
    obtain ⟨hp_mem, q, hq_pr, hq_lo, hq_hi, hoff⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_biUnion.mpr ⟨q, ?_, Finset.mem_filter.mpr ⟨hp_mem, hoff⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_lo, Nat.le_floor hq_hi⟩, hq_pr⟩
  -- For each q ∈ Q, bound # {p ∈ primesIcc X : offender a q p} using Beal55SplitHyp on K_q
  have hq_bound : ∀ q ∈ Q,
      (((primesIcc X).filter (offender a q)).card : ℝ) ≤
        ((primesIcc X).card : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) +
          7 * C * Real.sqrt X * Real.log X := by
    intro q hq
    obtain ⟨hq_Ioc, hq_pr⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_lo, hq_hi⟩ := Finset.mem_Ioc.mp hq_Ioc
    have hq_gt7 : 7 < q := lt_of_le_of_lt ((le_max_left _ _).trans hcut_big) hq_lo
    have hq_gtm : m < q := lt_of_le_of_lt
      (((le_max_left _ _).trans (le_max_right _ _)).trans hcut_big) hq_lo
    have hq_gta : a.natAbs < q := lt_of_le_of_lt
      (((le_max_right _ _).trans (le_max_right _ _)).trans hcut_big) hq_lo
    obtain ⟨K, hF, hNF, hGal, hdeg, hdiscr, hsplit_iff⟩ :=
      kummer_field_exists ha hnsq hm1 hmodd hab hb hu_sqf hau hq_pr.pos hq_pr.squarefree
    have hdeg_eq : Module.finrank ℚ K = q * (q - 1) :=
      hdeg.trans (kummerDeg_prime_large hm1 hq_pr (by omega) hq_gtm)
    -- Every p ∈ primesIcc X with offender a q p automatically satisfies q < p, hence max 7 (max q |a|) < p!
    have hoff_sub : (primesIcc X).filter (offender a q) ⊆
        (primesIcc X).filter (fun p => BK.SplitP K p) := by
      intro p hp
      obtain ⟨hp_mem, hoff⟩ := Finset.mem_filter.mp hp
      have hp_pr : p.Prime := (mem_primesIcc.mp hp_mem).2
      have hq_dvd_pm1 : q ∣ p - 1 := by
        have : Fact p.Prime := ⟨hp_pr⟩
        have ha0 : (a : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hoff.1
        have hord := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
        exact hoff.2.trans (Nat.div_dvd_of_dvd hord)
      have hq_lt_p : q < p := by
        have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp_pr.one_lt) hq_dvd_pm1
        omega
      have hp_big : max 7 (max q a.natAbs) < p := by omega
      refine Finset.mem_filter.mpr ⟨hp_mem, (hsplit_iff p hp_pr hp_big).mpr ?_⟩
      refine ⟨hoff.1, fun r hr hrdvd => ?_⟩
      have heq := (Nat.prime_dvd_prime_iff_eq hr hq_pr).mp hrdvd
      simpa [heq] using hoff.2
    have hcard_le : (((primesIcc X).filter (offender a q)).card : ℝ) ≤
        (((primesIcc X).filter (fun p => BK.SplitP K p)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hoff_sub)
    have hEst := hCheb K X hX100
    have hEst_clean : |(((primesIcc X).filter (fun p => BK.SplitP K p)).card : ℝ) -
        ((primesIcc X).card : ℝ) / (Module.finrank ℚ K : ℝ)| ≤
        C * Real.sqrt X * (Real.log X + Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ)) := by
      have heq1 : (primesIcc X).filter (fun p => BK.SplitP K p) =
          @Finset.filter ℕ (fun p => ∃ J : Fin (Module.finrank ℚ K) → Ideal (NumberField.RingOfIntegers K),
            Function.Injective J ∧ ∀ i, (J i).IsPrime ∧ (J i).absNorm = p)
            (fun _ => Classical.propDecidable _)
            (@Finset.filter ℕ Nat.Prime (fun _ => Classical.propDecidable _) (Finset.Icc 2 X)) := by
        unfold primesIcc BK.SplitP
        congr 1
      have heq2 : primesIcc X =
          @Finset.filter ℕ Nat.Prime (fun _ => Classical.propDecidable _) (Finset.Icc 2 X) := rfl
      rw [heq1, heq2]
      exact hEst
    have hEst_hi : (((primesIcc X).filter (fun p => BK.SplitP K p)).card : ℝ) ≤
        ((primesIcc X).card : ℝ) / (Module.finrank ℚ K : ℝ) +
          C * Real.sqrt X * (Real.log X + Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ)) := by
      linarith [(abs_le.mp hEst_clean).2]
    have hfin_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
      rw [hdeg_eq]
      exact_mod_cast (Nat.mul_pos hq_pr.pos (Nat.sub_pos_of_lt hq_pr.one_lt))
    have hdiscr_div : Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) ≤
        4 * Real.log (q : ℝ) + 2 * Real.log (a.natAbs : ℝ) :=
      (div_le_iff₀ hfin_pos).mpr hdiscr
    have hq_le_X : (q : ℝ) ≤ X := by
      have h1 : (q : ℝ) ≤ Real.sqrt X / (Real.log X) ^ 3 :=
        (Nat.cast_le.mpr hq_hi).trans (Nat.floor_le (by positivity))
      have h2' : Real.sqrt X / (Real.log X) ^ 3 ≤ Real.sqrt X :=
        div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ (by linarith))
      have h3 : Real.sqrt X ≤ X := by
        nlinarith [Real.sq_sqrt hXpos.le, show (1 : ℝ) ≤ X by exact_mod_cast (show 1 ≤ X by omega)]
      linarith
    have hlogq : Real.log (q : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast hq_pr.pos) hq_le_X
    have hdeg_cast : (Module.finrank ℚ K : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
      rw [hdeg_eq, Nat.cast_mul, Nat.cast_sub hq_pr.one_lt.le, Nat.cast_one]
    have herr : C * Real.sqrt X *
        (Real.log X + Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ)) ≤
        7 * C * Real.sqrt X * Real.log X := by
      have hinner : Real.log X + Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) ≤
          6 * Real.log X := by linarith
      have hfac : 0 ≤ C * Real.sqrt X := by positivity
      calc
        C * Real.sqrt X * (Real.log X + Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ))
            ≤ C * Real.sqrt X * (6 * Real.log X) := mul_le_mul_of_nonneg_left hinner hfac
        _ ≤ C * Real.sqrt X * (7 * Real.log X) := mul_le_mul_of_nonneg_left (by linarith) hfac
        _ = 7 * C * Real.sqrt X * Real.log X := by ring
    calc
      (((primesIcc X).filter (offender a q)).card : ℝ)
          ≤ (((primesIcc X).filter (fun p => BK.SplitP K p)).card : ℝ) := hcard_le
      _ ≤ ((primesIcc X).card : ℝ) / (Module.finrank ℚ K : ℝ) +
            C * Real.sqrt X * (Real.log X + Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ)) := hEst_hi
      _ ≤ ((primesIcc X).card : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) +
            7 * C * Real.sqrt X * Real.log X := by
          rw [← hdeg_cast]
          linarith only [herr]
  -- Sum over q ∈ Q
  have hcard_union :
      (((primesIcc X).filter (fun p =>
          ∃ q : ℕ, q.Prime ∧ hooleyCutoff X < q ∧ (q : ℝ) ≤ Real.sqrt X / (Real.log X) ^ 3 ∧
            offender a q p)).card : ℝ) ≤
        ∑ q ∈ Q, (((primesIcc X).filter (offender a q)).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
  have hsum_le :
      (∑ q ∈ Q, (((primesIcc X).filter (offender a q)).card : ℝ)) ≤
        ((primesIcc X).card : ℝ) * (∑ q ∈ Q, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) +
          (Q.card : ℝ) * (7 * C * Real.sqrt X * Real.log X) := by
    calc
      ∑ q ∈ Q, (((primesIcc X).filter (offender a q)).card : ℝ)
          ≤ ∑ q ∈ Q, (((primesIcc X).card : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) +
              7 * C * Real.sqrt X * Real.log X) := Finset.sum_le_sum hq_bound
      _ = (∑ q ∈ Q, ((primesIcc X).card : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) +
            ∑ _q ∈ Q, (7 * C * Real.sqrt X * Real.log X) := Finset.sum_add_distrib
      _ = ((primesIcc X).card : ℝ) * (∑ q ∈ Q, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) +
            (Q.card : ℝ) * (7 * C * Real.sqrt X * Real.log X) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun q _ => by ring
  -- Bound main sum ≤ (ε / 2) * (primesIcc X).card
  have hcut_pos : 1 ≤ hooleyCutoff X := by
    have : 7 ≤ hooleyCutoff X := (le_max_left _ _).trans hcut_big
    omega
  have hmain_sum : (∑ q ∈ Q, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) ≤ ε / 2 := by
    have hsubQ : Q ⊆ Finset.Ioc (hooleyCutoff X) M := Finset.filter_subset _ _
    have hnn : ∀ n ∈ Finset.Ioc (hooleyCutoff X) M,
        0 ≤ (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      intro n hn
      have h2n : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have : (2 : ℝ) ≤ n := by exact_mod_cast h2n
      have : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      positivity
    calc
      ∑ q ∈ Q, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))
          ≤ ∑ n ∈ Finset.Ioc (hooleyCutoff X) M, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubQ (fun n hn _ => hnn n hn)
      _ ≤ 1 / (hooleyCutoff X : ℝ) := sum_Ioc_inv_mul_pred_le hcut_pos
      _ ≤ ε / 2 := by
        have hge : 2 / ε ≤ (hooleyCutoff X : ℝ) :=
          (Nat.le_ceil (2 / ε)).trans (by exact_mod_cast hcut_eps)
        have hpos : (0 : ℝ) < hooleyCutoff X := by exact_mod_cast hcut_pos
        rw [div_le_iff₀ hpos]
        have := (div_le_iff₀ hε).mp hge
        linarith
  -- Bound error sum ≤ (ε / 2) * (primesIcc X).card
  have hQ_card : (Q.card : ℝ) ≤ Real.sqrt X / (Real.log X) ^ 3 := by
    have hle1 : Q.card ≤ M := by
      calc
        Q.card ≤ (Finset.Ioc (hooleyCutoff X) M).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = M - hooleyCutoff X := Nat.card_Ioc _ _
        _ ≤ M := Nat.sub_le _ _
    exact (Nat.cast_le.mpr hle1).trans (Nat.floor_le (by positivity))
  have herr_sum : (Q.card : ℝ) * (7 * C * Real.sqrt X * Real.log X) ≤
      (ε / 2) * ((primesIcc X).card : ℝ) := by
    have hcheb := chebyshev_primesIcc_lower (show 4 ≤ X by omega)
    have hC_step : 14 * C ≤ ε * Real.log 2 * Real.log X := by
      have h0 := (div_le_iff₀ (mul_pos hε h2)).mp hlog_C
      linarith
    calc
      (Q.card : ℝ) * (7 * C * Real.sqrt X * Real.log X)
          ≤ (Real.sqrt X / (Real.log X) ^ 3) * (7 * C * Real.sqrt X * Real.log X) :=
            mul_le_mul_of_nonneg_right hQ_card (by positivity)
      _ = 7 * C * X / (Real.log X) ^ 2 := by
            have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hXpos.le
            field_simp [hlpos.ne']
            nlinarith [hsq]
      _ ≤ (ε / 2) * ((primesIcc X).card : ℝ) := by
            rw [div_le_iff₀ (sq_pos_of_pos hlpos)]
            calc
              7 * C * X = (14 * C) * X / 2 := by ring
              _ ≤ (ε * Real.log 2 * Real.log X) * X / 2 := by gcongr
              _ = (ε / 2) * (X * Real.log 2) * Real.log X := by ring
              _ ≤ (ε / 2) * (((primesIcc X).card : ℝ) * Real.log X) * Real.log X := by gcongr
              _ = (ε / 2) * ((primesIcc X).card : ℝ) * (Real.log X) ^ 2 := by ring
  calc
    (((primesIcc X).filter (fun p =>
        ∃ q : ℕ, q.Prime ∧ hooleyCutoff X < q ∧ (q : ℝ) ≤ Real.sqrt X / (Real.log X) ^ 3 ∧
          offender a q p)).card : ℝ)
        ≤ ((primesIcc X).card : ℝ) * (∑ q ∈ Q, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) +
            (Q.card : ℝ) * (7 * C * Real.sqrt X * Real.log X) := hcard_union.trans hsum_le
    _ ≤ ((primesIcc X).card : ℝ) * (ε / 2) + (ε / 2) * ((primesIcc X).card : ℝ) :=
          (add_le_add (mul_le_mul_of_nonneg_left hmain_sum (Nat.cast_nonneg _)) herr_sum)
    _ = ε * ((primesIcc X).card : ℝ) := by ring

/-! ## Band 2: Narrow Tail `√X / (log X)^3 < q ≤ √X * (log X)^2` (via `MV73Hyp`) -/

private lemma narrow_block_bound (s : Finset ℕ) {y : ℝ} (hy : 0 < y)
    (hs : ∀ r ∈ s, Nat.Prime r ∧ y < (r : ℝ) ∧ (r : ℝ) ≤ y * 2) :
    (∑ r ∈ s, Real.log (r : ℝ) / (r : ℝ)) ≤ 2 * Real.log 4 := by
  have hsub : s ⊆ Nat.primesLE ⌊y * 2⌋₊ := fun r hr =>
    Nat.mem_primesLE.mpr ⟨Nat.le_floor (hs r hr).2.2, (hs r hr).1⟩
  have htheta : (∑ r ∈ s, Real.log (r : ℝ)) ≤ Real.log 4 * (y * 2) := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (x := y * 2) (by positivity))
    rw [Chebyshev.theta_eq_sum_primesLE]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun r hr _ =>
      Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hr).2.one_lt.le)
  calc
    _ ≤ ∑ r ∈ s, Real.log (r : ℝ) / y :=
      Finset.sum_le_sum fun r hr =>
        div_le_div_of_nonneg_left
          (Real.log_nonneg (by exact_mod_cast (hs r hr).1.one_lt.le)) hy (hs r hr).2.1.le
    _ ≤ Real.log 4 * (y * 2) / y := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right htheta hy.le
    _ = 2 * Real.log 4 := by field_simp

private lemma narrow_blocks_bound (n : ℕ) (s : Finset ℕ) {y : ℝ} (hy : 0 < y)
    (hs : ∀ r ∈ s, Nat.Prime r ∧ y < (r : ℝ) ∧ (r : ℝ) ≤ y * 2 ^ n) :
    (∑ r ∈ s, Real.log (r : ℝ) / (r : ℝ)) ≤ n * (2 * Real.log 4) := by
  classical
  induction n generalizing s with
  | zero =>
    have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun r hr => by
      have h := (hs r hr).2; simp only [pow_zero, mul_one] at h; exact h.1.not_ge h.2
    simp [he]
  | succ n ih =>
    let P := fun r : ℕ => (r : ℝ) ≤ y * 2 ^ n
    rw [← Finset.sum_filter_add_sum_filter_not s P, Nat.cast_succ, add_mul, one_mul]
    refine add_le_add (ih _ ?_) (narrow_block_bound _ (y := y * 2 ^ n) (by positivity) ?_)
    · intro r hr; obtain ⟨hr, hr'⟩ := Finset.mem_filter.mp hr
      exact ⟨(hs r hr).1, (hs r hr).2.1, hr'⟩
    · intro r hr; obtain ⟨hr, hr'⟩ := Finset.mem_filter.mp hr
      refine ⟨(hs r hr).1, lt_of_not_ge hr', ?_⟩
      simpa only [pow_succ, mul_assoc] using (hs r hr).2.2

private lemma narrow_window_sum (s : Finset ℕ) {x : ℝ} (hx : 0 < x) (hl : 2 ≤ Real.log x)
    (hs : ∀ r ∈ s, Nat.Prime r ∧ Real.sqrt x / (Real.log x) ^ 3 < (r : ℝ) ∧
      (r : ℝ) ≤ Real.sqrt x * (Real.log x) ^ 2) :
    (∑ r ∈ s, Real.log (r : ℝ) / (r : ℝ)) ≤ 24 * Real.log (Real.log x) := by
  have hl' : 0 < Real.log x := by linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hll : Real.log 2 ≤ Real.log (Real.log x) := Real.log_le_log (by norm_num) hl
  let n := ⌈5 * Real.log (Real.log x) / Real.log 2⌉₊
  have hpow : (Real.log x) ^ 5 ≤ (2 : ℝ) ^ n := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    exact (div_le_iff₀ h2).mp (Nat.le_ceil _)
  have hlen : Real.sqrt x * (Real.log x) ^ 2 ≤ Real.sqrt x / (Real.log x) ^ 3 * 2 ^ n := by
    calc
      Real.sqrt x * (Real.log x) ^ 2 = Real.sqrt x / (Real.log x) ^ 3 * (Real.log x) ^ 5 := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  refine (narrow_blocks_bound n s (y := Real.sqrt x / (Real.log x) ^ 3) (by positivity) ?_).trans ?_
  · intro r hr; exact ⟨(hs r hr).1, (hs r hr).2.1, (hs r hr).2.2.trans hlen⟩
  · have hll_pos : 0 < Real.log (Real.log x) := h2.trans_le hll
    have hn : (n : ℝ) < 5 * Real.log (Real.log x) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hn' := (lt_div_iff₀ h2).mp (show (n : ℝ) - 1 < 5 * Real.log (Real.log x) / Real.log 2 by linarith)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      have h := Real.log_pow (2 : ℝ) 2; norm_num at h; exact h
    rw [h4]
    linarith

lemma narrow_tail_bound (hMV : MV73Hyp) (a : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      (((primesIcc X).filter (fun p =>
          ∃ q : ℕ, q.Prime ∧ Real.sqrt X / (Real.log X) ^ 3 < (q : ℝ) ∧
            (q : ℝ) ≤ Real.sqrt X * (Real.log X) ^ 2 ∧ offender a q p)).card : ℝ) ≤
        ε * ((primesIcc X).card : ℝ) := by
  classical
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht := tendsto_log_nat_atTop
  have hc : 0 < min (1 / 16 : ℝ) (ε * Real.log 2 / 1536) := by positivity
  filter_upwards [
    eventually_ge_atTop 4,
    ht.eventually (eventually_ge_atTop 2),
    ht.eventually (Real.isLittleO_log_id_atTop.bound hc)
  ] with X hX4 hl2 hll_small
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlpos : 0 < Real.log (X : ℝ) := by linarith
  change ‖Real.log (Real.log X)‖ ≤ min (1 / 16 : ℝ) (ε * Real.log 2 / 1536) * ‖Real.log X‖ at hll_small
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlpos.le] at hll_small
  have hu := (le_abs_self _).trans hll_small
  have hsmall : Real.log (Real.log X) ≤ Real.log X / 16 := by
    have := hu.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hlpos.le); linarith
  have hεX : 1536 * Real.log (Real.log X) ≤ ε * Real.log 2 * Real.log X := by
    have := hu.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hlpos.le); linarith
  let prog := fun r : ℕ => (Finset.Icc 2 X).filter (fun p : ℕ => p.Prime ∧ p % r = 1 % r)
  let s := (Nat.primesLE ⌊Real.sqrt X * (Real.log X) ^ 2⌋₊).filter
    (fun r : ℕ => Real.sqrt X / (Real.log X) ^ 3 < (r : ℝ))
  have hs : ∀ r ∈ s, Nat.Prime r ∧ Real.sqrt X / (Real.log X) ^ 3 < (r : ℝ) ∧
      (r : ℝ) ≤ Real.sqrt X * (Real.log X) ^ 2 := by
    intro r hr
    obtain ⟨hr, hlo⟩ := Finset.mem_filter.mp hr
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hr
    exact ⟨hpr, hlo, (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))⟩
  have hsub :
      (primesIcc X).filter (fun p =>
          ∃ q : ℕ, q.Prime ∧ Real.sqrt X / (Real.log X) ^ 3 < (q : ℝ) ∧
            (q : ℝ) ≤ Real.sqrt X * (Real.log X) ^ 2 ∧ offender a q p) ⊆
        s.biUnion prog := by
    intro p hp
    obtain ⟨hp_mem, q, hq_pr, hq_lo, hq_hi, hoff⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp_Icc, hp_pr⟩ := mem_primesIcc.mp hp_mem
    have hq_dvd_pm1 : q ∣ p - 1 := by
      have : Fact p.Prime := ⟨hp_pr⟩
      have ha0 : (a : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hoff.1
      have hord := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
      exact hoff.2.trans (Nat.div_dvd_of_dvd hord)
    have hmod : p % q = 1 % q :=
      ((Nat.modEq_iff_dvd' (by have := hp_pr.two_le; omega : 1 ≤ p)).mpr hq_dvd_pm1).symm
    refine Finset.mem_biUnion.mpr ⟨q, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hq_hi, hq_pr⟩, hq_lo⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hp_Icc, hp_pr, hmod⟩
  -- Per-r Brun-Titchmarsh bound
  have hprog : ∀ r ∈ s, ((prog r).card : ℝ) * (Real.log X) ^ 2 ≤
      64 * X * (Real.log (r : ℝ) / (r : ℝ)) := by
    intro r hr
    obtain ⟨hpr, hlo, hhi⟩ := hs r hr
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hpr.two_le
    have hr0 : (0 : ℝ) < r := by linarith
    have h1 := Real.log_le_log (by positivity) hlo.le
    have h2' := Real.log_le_log hr0 hhi
    rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt hXpos.le, Real.log_pow] at h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt hXpos.le, Real.log_pow] at h2'
    norm_num only [Nat.cast_ofNat] at h1 h2'
    have hrlog : Real.log X ≤ 4 * Real.log (r : ℝ) := by linarith
    have hden : Real.log X / 4 ≤ Real.log ((X : ℝ) / r) := by
      rw [Real.log_div hXpos.ne' hr0.ne']; linarith
    have hrx : (r : ℝ) < X := by
      apply (Real.log_lt_log_iff hr0 hXpos).mp
      rw [Real.log_div hXpos.ne' hr0.ne'] at hden; linarith
    have hφ : (r : ℝ) / 2 ≤ r.totient := by
      rw [Nat.totient_prime hpr, Nat.cast_sub hpr.one_lt.le, Nat.cast_one]; linarith
    have hBT := hMV (X : ℝ) r 1 hpr.one_lt.le hrx (Nat.coprime_one_left r)
    rw [Nat.floor_natCast] at hBT
    have hBT_prog : ((prog r).card : ℝ) ≤ 2 * X / ((r.totient : ℝ) * Real.log (X / (r : ℝ))) := by
      convert hBT using 2
      congr 1; ext p; simp [prog]
    have hcount : ((prog r).card : ℝ) ≤ 2 * X / (((r : ℝ) / 2) * (Real.log X / 4)) :=
      hBT_prog.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul hφ hden (by positivity) (by positivity)))
    calc
      ((prog r).card : ℝ) * (Real.log X) ^ 2
          ≤ 2 * X / (((r : ℝ) / 2) * (Real.log X / 4)) * (Real.log X) ^ 2 :=
            mul_le_mul_of_nonneg_right hcount (sq_nonneg _)
      _ = 16 * X * Real.log X / r := by field_simp; norm_num
      _ ≤ 16 * X * (4 * Real.log (r : ℝ)) / r :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrlog (by positivity)) hr0.le
      _ = 64 * X * (Real.log (r : ℝ) / (r : ℝ)) := by ring
  have hcheb := chebyshev_primesIcc_lower hX4
  have hunion : ((s.biUnion prog).card : ℝ) * (Real.log X) ^ 2 ≤
      1536 * X * Real.log (Real.log X) := by
    have hcard : ((s.biUnion prog).card : ℝ) ≤ ∑ r ∈ s, ((prog r).card : ℝ) := by
      rw [← Nat.cast_sum]; exact Nat.cast_le.mpr Finset.card_biUnion_le
    calc
      ((s.biUnion prog).card : ℝ) * (Real.log X) ^ 2
          ≤ (∑ r ∈ s, ((prog r).card : ℝ)) * (Real.log X) ^ 2 :=
            mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ ≤ 64 * X * ∑ r ∈ s, Real.log (r : ℝ) / (r : ℝ) := by
            rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_le_sum hprog
      _ ≤ 64 * X * (24 * Real.log (Real.log X)) :=
            mul_le_mul_of_nonneg_left (narrow_window_sum s hXpos hl2 hs) (by positivity)
      _ = 1536 * X * Real.log (Real.log X) := by ring
  have hcard_le : (((primesIcc X).filter (fun p =>
      ∃ q : ℕ, q.Prime ∧ Real.sqrt X / (Real.log X) ^ 3 < (q : ℝ) ∧
        (q : ℝ) ≤ Real.sqrt X * (Real.log X) ^ 2 ∧ offender a q p)).card : ℝ) ≤
      ((s.biUnion prog).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hlpos)
  calc
    (((primesIcc X).filter (fun p =>
        ∃ q : ℕ, q.Prime ∧ Real.sqrt X / (Real.log X) ^ 3 < (q : ℝ) ∧
          (q : ℝ) ≤ Real.sqrt X * (Real.log X) ^ 2 ∧ offender a q p)).card : ℝ) * (Real.log X) ^ 2
        ≤ ((s.biUnion prog).card : ℝ) * (Real.log X) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
    _ ≤ 1536 * X * Real.log (Real.log X) := hunion
    _ = X * (1536 * Real.log (Real.log X)) := by ring
    _ ≤ X * (ε * Real.log 2 * Real.log X) := mul_le_mul_of_nonneg_left hεX hXpos.le
    _ = ε * (X * Real.log 2) * Real.log X := by ring
    _ ≤ ε * (((primesIcc X).card : ℝ) * Real.log X) * Real.log X := by gcongr
    _ = ε * ((primesIcc X).card : ℝ) * (Real.log X) ^ 2 := by ring

/-! ## Band 3: Huge Tail `√X * (log X)^2 < q` (via `FiHugeHyp`) -/

lemma huge_tail_bound (hHuge : FiHugeHyp) {a : ℤ} (ha : 1 < |a|) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      (((primesIcc X).filter (fun p =>
          ∃ q : ℕ, q.Prime ∧ Real.sqrt X * (Real.log X) ^ 2 < (q : ℝ) ∧ offender a q p)).card : ℝ) ≤
        ε * ((primesIcc X).card : ℝ) := by
  classical
  obtain ⟨C, hC, hFi⟩ := hHuge a ha
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [
    eventually_ge_atTop 16,
    tendsto_log_nat_atTop.eventually (eventually_ge_atTop (max 1 (C / (ε * Real.log 2))))
  ] with X hX16 hlog
  have hl1 : 1 ≤ Real.log (X : ℝ) := (le_max_left _ _).trans hlog
  have hlpos : 0 < Real.log (X : ℝ) := by linarith
  have hlC : C / (ε * Real.log 2) ≤ Real.log (X : ℝ) := (le_max_right _ _).trans hlog
  have hsub :
      (primesIcc X).filter (fun p =>
          ∃ q : ℕ, q.Prime ∧ Real.sqrt X * (Real.log X) ^ 2 < (q : ℝ) ∧ offender a q p) ⊆
        (Finset.range (X + 1)).filter (fun p =>
          p.Prime ∧ ¬ (p : ℤ) ∣ a ∧
            ∃ q : ℕ, q.Prime ∧ Real.sqrt X * (Real.log X) ^ 2 < (q : ℝ) ∧
              q ∣ (p - 1) / orderOf (a : ZMod p)) := by
    intro p hp
    obtain ⟨hp_mem, q, hq_pr, hq_gt, hndvd, hqdvd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp_Icc, hp_pr⟩ := mem_primesIcc.mp hp_mem
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      hp_pr, hndvd, q, hq_pr, hq_gt, hqdvd⟩
  have hFi_clean :
      (((Finset.range (X + 1)).filter (fun p : ℕ =>
          p.Prime ∧ ¬ (p : ℤ) ∣ a ∧
            ∃ q : ℕ, q.Prime ∧ Real.sqrt X * (Real.log X) ^ 2 < (q : ℝ) ∧
              q ∣ (p - 1) / orderOf (a : ZMod p))).card : ℝ) ≤
        C * X / (Real.log X) ^ 5 := by
    have heq : (Finset.range (X + 1)).filter (fun p : ℕ =>
          p.Prime ∧ ¬ (p : ℤ) ∣ a ∧
            ∃ q : ℕ, q.Prime ∧ Real.sqrt X * (Real.log X) ^ 2 < (q : ℝ) ∧
              q ∣ (p - 1) / orderOf (a : ZMod p)) =
        @Finset.filter ℕ (fun p =>
          p.Prime ∧ (¬ (p : ℤ) ∣ a ∧
            ∃ q : ℕ, q.Prime ∧ Real.sqrt X * (Real.log X) ^ 2 < (q : ℝ) ∧
              q ∣ (p - 1) / orderOf (a : ZMod p)))
          (fun _ => Classical.propDecidable _) (Finset.range (X + 1)) := by
      ext p; simp
    rw [heq]
    exact hFi X hX16
  have h1 : (((primesIcc X).filter (fun p =>
      ∃ q : ℕ, q.Prime ∧ Real.sqrt X * (Real.log X) ^ 2 < (q : ℝ) ∧ offender a q p)).card : ℝ) ≤
      C * X / (Real.log X) ^ 5 :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hFi_clean
  have hcheb := chebyshev_primesIcc_lower (show 4 ≤ X by omega)
  have hpow4 : Real.log X ≤ (Real.log X) ^ 4 := by
    calc
      Real.log X = Real.log X * 1 := (mul_one _).symm
      _ ≤ Real.log X * (Real.log X) ^ 3 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hl1) hlpos.le
      _ = (Real.log X) ^ 4 := by ring
  have hC_le : C ≤ ε * Real.log 2 * (Real.log X) ^ 4 := by
    have h0 := (div_le_iff₀ (by positivity)).mp hlC
    nlinarith [hpow4, mul_pos hε h2]
  refine h1.trans ?_
  rw [div_le_iff₀ (pow_pos hlpos 5)]
  calc
    C * (X : ℝ) ≤ (ε * Real.log 2 * (Real.log X) ^ 4) * X :=
      mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg X)
    _ = ε * (X * Real.log 2) * (Real.log X) ^ 4 := by ring
    _ ≤ ε * (((primesIcc X).card : ℝ) * Real.log X) * (Real.log X) ^ 4 := by gcongr
    _ = ε * ((primesIcc X).card : ℝ) * (Real.log X) ^ 5 := by ring

/-! ## Master Exported Theorem of Worker 2: All 3 Tail Bands Combined -/

theorem hooley_tails_o_pi (hSplit : Beal55SplitHyp) (hMV : MV73Hyp) (hHuge : FiHugeHyp)
    {a b u : ℤ} {m : ℕ}
    (ha : 1 < |a|) (hnsq : ¬ IsSquare a)
    (hm1 : 1 ≤ m) (hmodd : Odd m) (hab : a = b ^ m)
    (hb : ∀ q : ℕ, q.Prime → Odd q → ∀ v : ℤ, b ≠ v ^ q)
    (hu_sqf : Squarefree u) (hau : ∃ c : ℤ, a = u * c ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      (((primesIcc X).filter (fun p =>
          ∃ q : ℕ, q.Prime ∧ hooleyCutoff X < q ∧ offender a q p)).card : ℝ) ≤
        ε * ((primesIcc X).card : ℝ) := by
  classical
  have hε3 : 0 < ε / 3 := by linarith
  filter_upwards [
    medium_tail_bound hSplit ha hnsq hm1 hmodd hab hb hu_sqf hau hε3,
    narrow_tail_bound hMV a hε3,
    huge_tail_bound hHuge ha hε3
  ] with X hmed hnar hhug
  let S_all := (primesIcc X).filter (fun p => ∃ q : ℕ, q.Prime ∧ hooleyCutoff X < q ∧ offender a q p)
  let S_med := (primesIcc X).filter (fun p =>
    ∃ q : ℕ, q.Prime ∧ hooleyCutoff X < q ∧ (q : ℝ) ≤ Real.sqrt X / (Real.log X) ^ 3 ∧ offender a q p)
  let S_nar := (primesIcc X).filter (fun p =>
    ∃ q : ℕ, q.Prime ∧ Real.sqrt X / (Real.log X) ^ 3 < (q : ℝ) ∧
      (q : ℝ) ≤ Real.sqrt X * (Real.log X) ^ 2 ∧ offender a q p)
  let S_hug := (primesIcc X).filter (fun p =>
    ∃ q : ℕ, q.Prime ∧ Real.sqrt X * (Real.log X) ^ 2 < (q : ℝ) ∧ offender a q p)
  have hcover : S_all ⊆ S_med ∪ S_nar ∪ S_hug := by
    intro p hp
    obtain ⟨hp_mem, q, hq_pr, hq_lo, hoff⟩ := Finset.mem_filter.mp hp
    by_cases h1 : (q : ℝ) ≤ Real.sqrt X / (Real.log X) ^ 3
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hp_mem, q, hq_pr, hq_lo, h1, hoff⟩))
    · push Not at h1
      by_cases h2 : (q : ℝ) ≤ Real.sqrt X * (Real.log X) ^ 2
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hp_mem, q, hq_pr, h1, h2, hoff⟩))
      · push Not at h2
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hp_mem, q, hq_pr, h2, hoff⟩)
  have hcard : (S_all.card : ℝ) ≤ (S_med.card : ℝ) + S_nar.card + S_hug.card := by
    exact_mod_cast (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  linarith

end ArtinHooleyArtinConstantNonpower
