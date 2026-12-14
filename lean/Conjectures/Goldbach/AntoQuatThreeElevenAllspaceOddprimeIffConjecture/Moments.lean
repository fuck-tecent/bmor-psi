import Conjectures.Goldbach.AntoQuatThreeElevenAllspaceOddprimeIffConjecture.Selberg
import Conjectures.Goldbach.AntoQuatThreeElevenAllspaceOddprimeIffConjecture.Common
import New.Main

-- Apache-2.0. Adapted from the Goldbach community AgocQuatThreeFiveAllspaceOddprimeIffConjecture.

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).
-- Short character sums adapted from goldbach-proofs 7e36bd867,
-- SingleNGeneral2sEnergyGrh (SelbergExplicitCore, SelbergGrhMeanSquare) and
-- alexivy, KcOmegaVeryShortAsymptotic (MinorArcsChar, MinorArcs).

namespace Q311
open Finset Real Complex MeasureTheory Set
open scoped BigOperators Classical
noncomputable section

lemma norm_sum_vonMangoldt_noncoprime_le {q N : ℕ} (hq : 1 ≤ q) (hN : 2 ≤ N)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    ‖∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q), w n * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
      6 * Real.log (q + 2 : ℝ) * (Real.log (N + 2 : ℝ)) ^ 2 := by
  let K := Nat.log 2 N + 1
  have hsub : (S.filter (fun n => ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0)) ⊆
      q.primeFactors.biUnion (fun p => (Finset.Icc 1 K).image (fun k => p ^ k)) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnS, hncop, hlam⟩ := hn
    have hI := Finset.mem_Icc.mp (hS hnS)
    have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hlam
    rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hprime, hkpos, rfl⟩
    have hpdvd : p ∣ q := by
      by_contra hndvd
      have hcop_p : Nat.Coprime p q := hprime.coprime_iff_not_dvd.mpr hndvd
      exact hncop (hcop_p.pow_left k)
    rw [Finset.mem_biUnion]
    refine ⟨p, Nat.mem_primeFactors.mpr ⟨hprime, hpdvd, by omega⟩, ?_⟩
    rw [Finset.mem_image]
    refine ⟨k, Finset.mem_Icc.mpr ⟨hkpos, ?_⟩, rfl⟩
    have h2k : 2 ^ k ≤ N := le_trans (Nat.pow_le_pow_left hprime.two_le k) hI.2
    have hlog := Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2k
    omega
  have h1 : ‖∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q), w n * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
      ∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
        ArithmeticFunction.vonMangoldt n := by
    have hrew : ∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q), w n * (ArithmeticFunction.vonMangoldt n : ℂ) =
        ∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
          w n * (ArithmeticFunction.vonMangoldt n : ℂ) := by
      symm
      refine Finset.sum_subset (fun n hn => by
        rw [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩) ?_
      intro n hn hnot
      rw [Finset.mem_filter] at hn hnot
      have h0 : ArithmeticFunction.vonMangoldt n = 0 := by
        by_contra hne; exact hnot ⟨hn.1, hn.2, hne⟩
      simp [h0]
    rw [hrew]
    calc ‖∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
            w n * (ArithmeticFunction.vonMangoldt n : ℂ)‖
        ≤ ∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
            ‖w n * (ArithmeticFunction.vonMangoldt n : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
            ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (hw n)
  have h2 : ∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
        ArithmeticFunction.vonMangoldt n ≤
      ((q.primeFactors.card * K : ℕ) : ℝ) * Real.log (N + 2 : ℝ) := by
    have hle_log : ∀ n ∈ S.filter (fun n => ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
        ArithmeticFunction.vonMangoldt n ≤ Real.log (N + 2 : ℝ) := by
      intro n hn
      have hnI := Finset.mem_Icc.mp (hS (Finset.mem_filter.mp hn).1)
      exact le_trans ArithmeticFunction.vonMangoldt_le_log
        (Real.log_le_log (by exact_mod_cast hnI.1) (by exact_mod_cast (by omega : n ≤ N + 2)))
    have hcard : (S.filter (fun n => ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0)).card ≤
        q.primeFactors.card * K := by
      calc _ ≤ (q.primeFactors.biUnion (fun p => (Finset.Icc 1 K).image (fun k => p ^ k))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ _p ∈ q.primeFactors, ((Finset.Icc 1 K).image (fun k => _p ^ k)).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ q.primeFactors, (Finset.Icc 1 K).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = q.primeFactors.card * K := by simp
    calc ∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
          ArithmeticFunction.vonMangoldt n
        ≤ ∑ _n ∈ S.filter (fun n => ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
          Real.log (N + 2 : ℝ) := Finset.sum_le_sum hle_log
      _ = ((S.filter (fun n => ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0)).card : ℝ) *
          Real.log (N + 2 : ℝ) := by simp
      _ ≤ ((q.primeFactors.card * K : ℕ) : ℝ) * Real.log (N + 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg (by linarith))
  have hlog2_ge : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h1
  have hpf_le : (q.primeFactors.card : ℝ) ≤ 2 * Real.log (q + 2 : ℝ) := by
    have h2pow : 2 ^ q.primeFactors.card ≤ q := by
      have hprod : ∏ p ∈ q.primeFactors, p ∣ q := Nat.prod_primeFactors_dvd q
      calc 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ q.primeFactors, p := Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ q := Nat.le_of_dvd (by omega) hprod
    have hlog := Real.log_le_log (by positivity) (show ((2 ^ q.primeFactors.card : ℕ) : ℝ) ≤ (q + 2 : ℝ) by
      have : (2 ^ q.primeFactors.card : ℕ) ≤ q + 2 := by omega
      exact_mod_cast this)
    rw [Nat.cast_pow, Real.log_pow] at hlog
    norm_num at hlog
    nlinarith
  have hK_le : (K : ℝ) ≤ 3 * Real.log (N + 2 : ℝ) := by
    have h2pow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hlog := Real.log_le_log (by positivity) (show (2 : ℝ) ^ (Nat.log 2 N) ≤ (N + 2 : ℝ) by linarith)
    rw [Real.log_pow] at hlog
    have hlogN2 : (1 : ℝ) ≤ Real.log (N + 2 : ℝ) := by
      have hN2 : (4 : ℝ) ≤ (N + 2 : ℝ) := by exact_mod_cast (show 4 ≤ N + 2 by omega)
      have : Real.exp 1 ≤ (N + 2 : ℝ) := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
    dsimp [K]; push_cast
    nlinarith
  calc ‖∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q), w n * (ArithmeticFunction.vonMangoldt n : ℂ)‖
      ≤ ((q.primeFactors.card * K : ℕ) : ℝ) * Real.log (N + 2 : ℝ) := h1.trans h2
    _ = (q.primeFactors.card : ℝ) * (K : ℝ) * Real.log (N + 2 : ℝ) := by push_cast; ring
    _ ≤ (2 * Real.log (q + 2 : ℝ)) * (3 * Real.log (N + 2 : ℝ)) * Real.log (N + 2 : ℝ) := by
        have hnn1 : 0 ≤ Real.log (N + 2 : ℝ) := Real.log_nonneg (by linarith)
        have hnn2 : 0 ≤ Real.log (q + 2 : ℝ) := Real.log_nonneg (by
          have : (1 : ℝ) ≤ (q + 2 : ℝ) := by exact_mod_cast (show 1 ≤ q + 2 by omega)
          exact this)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hpf_le hK_le (Nat.cast_nonneg _) (by positivity)) hnn1
    _ = 6 * Real.log (q + 2 : ℝ) * (Real.log (N + 2 : ℝ)) ^ 2 := by ring

lemma int_window_iff (k : ℤ) (L n : ℕ) {x : ℝ} (hx0 : (k : ℝ) ≤ x) (hx1 : x < (k : ℝ) + 1) :
    (x < (n : ℝ) ∧ (n : ℝ) ≤ x + (L : ℝ)) ↔ (k < (n : ℤ) ∧ (n : ℤ) ≤ k + (L : ℤ)) := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have : (k : ℝ) < (n : ℝ) := lt_of_le_of_lt hx0 h1
      exact_mod_cast this
    · have : (n : ℝ) < ((k + (L : ℤ) : ℤ) : ℝ) + 1 := by push_cast; linarith
      have hlt : (n : ℤ) < k + (L : ℤ) + 1 := by exact_mod_cast this
      omega
  · rintro ⟨h1, h2⟩
    constructor
    · have hge : k + 1 ≤ (n : ℤ) := by omega
      have hgeR : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hge
      linarith
    · have hleR : (n : ℝ) ≤ (k : ℝ) + (L : ℝ) := by exact_mod_cast h2
      linarith

set_option maxHeartbeats 800000 in

lemma selberg_imprimitive_discrete_L2 (hGRH : Q311SingleN2sSelberg.GRHProp) :
    ∃ C_S : ℝ, 0 < C_S ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (Y L : ℕ), 1000 ≤ Y → q ≤ Y → 1 ≤ L → L ≤ Y / 100 →
      ∑ k ∈ Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ),
        ‖∑ n ∈ (Finset.Icc 1 (4 * Y)).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + (L : ℤ)),
          (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) -
            (if χ = 1 then (1 : ℂ) else 0))‖ ^ 2 ≤
        C_S * (L : ℝ) * (Y : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 6 := by
  obtain ⟨C0, hC0, hSelb⟩ := Q311SingleN2sSelberg.selberg_primitive_mean_square hGRH
  refine ⟨2 * C0 + 1000, by positivity, ?_⟩
  intro q _ χ Y L hY hqY hL1 hLY
  let d := χ.conductor
  have hd_dvd : d ∣ q := χ.conductor_dvd_level
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hq_pos
  have : NeZero d := ⟨hd_pos.ne'⟩
  let χs : DirichletCharacter ℂ d := χ.primitiveCharacter
  have hχs_prim : χs.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hd_le_Y : (d : ℝ) ≤ (Y : ℝ) := by exact_mod_cast le_trans (Nat.le_of_dvd hq_pos hd_dvd) hqY
  have hPrim := hSelb d χs hχs_prim (Y : ℝ) (L : ℝ)
    (by exact_mod_cast hY) hd_le_Y (by exact_mod_cast hL1)
    (by
      have h100 : 100 * L ≤ Y := by omega
      have h100R : (100 : ℝ) * (L : ℝ) ≤ (Y : ℝ) := by exact_mod_cast h100
      linarith)
  have hd1_iff : d = 1 ↔ χ = 1 := by
    constructor
    · intro hd1
      have hχs1 : χs = 1 := by
        ext x
        have : Subsingleton (ZMod d) := by rw [hd1]; infer_instance
        have hx1 : x = 1 := Subsingleton.elim x 1
        rw [hx1]
        simp
      have hcl := DirichletCharacter.changeLevel_primitiveCharacter χ
      rw [← hcl]
      change DirichletCharacter.changeLevel hd_dvd χs = 1
      rw [hχs1, map_one]
    · intro h1
      subst h1
      exact DirichletCharacter.conductor_one
  let Fint : ℝ → ℝ := fun x =>
    ‖(∑ n ∈ Finset.Icc 1 ⌊4 * (Y : ℝ)⌋₊,
        if x < (n : ℝ) ∧ (n : ℝ) ≤ x + (L : ℝ) then
          χs (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0) -
      (if d = 1 then (L : ℂ) else 0)‖ ^ 2
  have hstep : ∀ k ∈ Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ),
      ‖∑ n ∈ (Finset.Icc 1 (4 * Y)).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + (L : ℤ)),
          (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) -
            (if χ = 1 then (1 : ℂ) else 0))‖ ^ 2 ≤
        2 * (∫ x in (k : ℝ)..((k : ℝ) + 1), Fint x) +
        2 * (12 * Real.log (q + 2 : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 2) ^ 2 := by
    intro k hk
    have hkI := Finset.mem_Icc.mp hk
    let W := (Finset.Icc 1 (4 * Y)).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + (L : ℤ))
    have hW_card : W.card = L := by
      have hWeq : W = Finset.Ioc k.toNat (k.toNat + L) := by
        ext n; simp only [W, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        omega
      rw [hWeq, Nat.card_Ioc]; omega
    have hsum_const : ∑ _n ∈ W, (if χ = 1 then (1 : ℂ) else 0) = if d = 1 then (L : ℂ) else 0 := by
      rw [Finset.sum_const, hW_card, nsmul_eq_mul]
      by_cases hχ1 : χ = 1
      · rw [ite_eq_left_iff.mpr fun hc => (hc hχ1).elim,
            ite_eq_left_iff.mpr fun hc => (hc (hd1_iff.mpr hχ1)).elim, mul_one]
      · rw [ite_eq_right_iff.mpr fun h => (hχ1 h).elim,
            ite_eq_right_iff.mpr fun h => (hχ1 (hd1_iff.mp h)).elim, mul_zero]
    have hdiff_pt : ‖(∑ n ∈ W, (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) -
          (if χ = 1 then (1 : ℂ) else 0))) -
        ((∑ n ∈ W, χs (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
          (if d = 1 then (L : ℂ) else 0))‖ ≤
        12 * Real.log (q + 2 : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 2 := by
      rw [Finset.sum_sub_distrib, hsum_const]
      have hsub_eq : (∑ n ∈ W, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
            (if d = 1 then (L : ℂ) else 0) -
          ((∑ n ∈ W, χs (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
            (if d = 1 then (L : ℂ) else 0)) =
          ∑ n ∈ W.filter (fun n => ¬ Nat.Coprime n q),
            (χ (n : ZMod q) - χs (n : ZMod d)) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
        have h1 : (∑ n ∈ W, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
              (∑ n ∈ W, χs (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) =
            ∑ n ∈ W, (χ (n : ZMod q) - χs (n : ZMod d)) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun n _ => by ring
        rw [sub_sub_sub_cancel_right, h1]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
        have hcop : Nat.Coprime n q := by
          by_contra hnc; exact hnot (Finset.mem_filter.mpr ⟨hn, hnc⟩)
        have hsame : χs (n : ZMod d) = χ (n : ZMod q) := by
          have hcl := DirichletCharacter.changeLevel_primitiveCharacter χ
          have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hcop
          rcases hu with ⟨u, hu_eq⟩
          rw [← hcl, ← hu_eq]
          change χs (n : ZMod d) = DirichletCharacter.changeLevel hd_dvd χs (u : ZMod q)
          rw [DirichletCharacter.changeLevel_eq_cast_of_dvd χs hd_dvd u, hu_eq, ZMod.cast_natCast hd_dvd]
        rw [hsame, sub_self, zero_mul]
      rw [hsub_eq]
      have h2 := norm_sum_vonMangoldt_noncoprime_le (q := q) (N := 4 * Y) (by omega) (by omega)
        W (Finset.filter_subset _ _) (fun n => (χ (n : ZMod q) - χs (n : ZMod d)) / 2) (fun n => by
          rw [norm_div, Complex.norm_ofNat]
          have h1' : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _
          have h2' : ‖χs (n : ZMod d)‖ ≤ 1 := χs.norm_le_one _
          have htri := norm_sub_le (χ (n : ZMod q)) (χs (n : ZMod d))
          linarith)
      push_cast at h2
      have hpull2 : ∑ n ∈ W.filter (fun n => ¬ Nat.Coprime n q),
            (χ (n : ZMod q) - χs (n : ZMod d)) * (ArithmeticFunction.vonMangoldt n : ℂ) =
          (2 : ℂ) * ∑ n ∈ W.filter (fun n => ¬ Nat.Coprime n q),
            ((χ (n : ZMod q) - χs (n : ZMod d)) / 2) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      rw [hpull2, norm_mul, Complex.norm_ofNat]
      linarith
    have hconst_int : ∫ x in (k : ℝ)..((k : ℝ) + 1), Fint x =
        ‖(∑ n ∈ W, χs (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
          (if d = 1 then (L : ℂ) else 0)‖ ^ 2 := by
      have hfloor : ⌊4 * (Y : ℝ)⌋₊ = 4 * Y := by
        rw [show 4 * (Y : ℝ) = ((4 * Y : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      have hcongr : ∀ x ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1),
          Fint x =
          ‖(∑ n ∈ W, χs (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
            (if d = 1 then (L : ℂ) else 0)‖ ^ 2 := by
        intro x hx
        dsimp [Fint]
        rw [hfloor]
        congr 3
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext n; simp only [W, Finset.mem_filter]
        exact and_congr_right fun _ => int_window_iff k L n hx.1 hx.2
      have h_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioc (k : ℝ) ((k : ℝ) + 1))),
          Fint x =
          ‖(∑ n ∈ W, χs (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
            (if d = 1 then (L : ℂ) else 0)‖ ^ 2 := by
        have hlt_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioc (k : ℝ) ((k : ℝ) + 1))), x ≠ (k : ℝ) + 1 := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          have hnull : volume ({(k : ℝ) + 1} : Set ℝ) = 0 := volume_singleton
          filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx _
          exact hx
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hlt_ae] with x hx hne
        exact hcongr x ⟨hx.1.le, lt_of_le_of_ne hx.2 hne⟩
      rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_congr_ae h_ae,
          ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const]
      simp
    rw [hconst_int]
    have htri : ‖∑ n ∈ W, (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) -
          (if χ = 1 then (1 : ℂ) else 0))‖ ≤
        ‖(∑ n ∈ W, χs (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
          (if d = 1 then (L : ℂ) else 0)‖ +
        12 * Real.log (q + 2 : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 2 := by
      have h1 := norm_le_norm_add_norm_sub'
        (∑ n ∈ W, (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) -
          (if χ = 1 then (1 : ℂ) else 0)))
        ((∑ n ∈ W, χs (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
          (if d = 1 then (L : ℂ) else 0))
      linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖(∑ n ∈ W, χs (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
      (if d = 1 then (L : ℂ) else 0)‖ - 12 * Real.log (q + 2 : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 2)]
  have hsum_step : ∑ k ∈ Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ),
      ‖∑ n ∈ (Finset.Icc 1 (4 * Y)).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + (L : ℤ)),
        (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) -
          (if χ = 1 then (1 : ℂ) else 0))‖ ^ 2 ≤
      2 * (∑ k ∈ Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ),
        ∫ x in (k : ℝ)..((k : ℝ) + 1), Fint x) +
      ((Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ)).card : ℝ) *
        (2 * (12 * Real.log (q + 2 : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 2) ^ 2) := by
    calc _ ≤ ∑ k ∈ Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ),
            (2 * (∫ x in (k : ℝ)..((k : ℝ) + 1), Fint x) +
              2 * (12 * Real.log (q + 2 : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 2) ^ 2) :=
          Finset.sum_le_sum hstep
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hFint_ii : ∀ u v : ℝ, IntervalIntegrable Fint volume u v := by
    intro u v
    have hmeas : Measurable Fint := by
      dsimp [Fint]
      refine ((Measurable.sub ?_ measurable_const).norm.pow_const 2)
      refine Finset.measurable_sum _ fun n _ => ?_
      have hs : MeasurableSet {x : ℝ | x < (n : ℝ) ∧ (n : ℝ) ≤ x + (L : ℝ)} :=
        (measurableSet_lt measurable_id measurable_const).inter
          (measurableSet_le measurable_const (measurable_id.add measurable_const))
      exact Measurable.ite hs measurable_const measurable_const
    have hbd : ∃ B : ℝ, ∀ x : ℝ, ‖Fint x‖ ≤ B := by
      let B0 : ℝ := ∑ n ∈ Finset.Icc 1 ⌊4 * (Y : ℝ)⌋₊, ArithmeticFunction.vonMangoldt n + (L : ℝ)
      refine ⟨B0 ^ 2, fun x => ?_⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      have h1 : ‖(∑ n ∈ Finset.Icc 1 ⌊4 * (Y : ℝ)⌋₊,
          if x < (n : ℝ) ∧ (n : ℝ) ≤ x + (L : ℝ) then
            χs (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0)‖ ≤
          ∑ n ∈ Finset.Icc 1 ⌊4 * (Y : ℝ)⌋₊, ArithmeticFunction.vonMangoldt n := by
        calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌊4 * (Y : ℝ)⌋₊,
              ‖if x < (n : ℝ) ∧ (n : ℝ) ≤ x + (L : ℝ) then
                χs (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.Icc 1 ⌊4 * (Y : ℝ)⌋₊, ArithmeticFunction.vonMangoldt n := by
              refine Finset.sum_le_sum fun n _ => ?_
              split_ifs
              · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χs.norm_le_one _)
              · rw [norm_zero]; exact ArithmeticFunction.vonMangoldt_nonneg
      have h2 : ‖(if d = 1 then (L : ℂ) else 0)‖ ≤ (L : ℝ) := by
        split_ifs <;> simp
      exact (norm_sub_le _ _).trans (by dsimp [B0]; linarith)
    obtain ⟨B, hB⟩ := hbd
    have hIO : ∀ s t : ℝ, s ≤ t → IntegrableOn Fint (Set.Ioc s t) volume := fun s t _ =>
      Integrable.mono' (g := fun _ => max B 0) (integrableOn_const (by simp)) hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => (hB x).trans (le_max_left _ _))
    rw [intervalIntegrable_iff]
    rcases le_total u v with huv | hvu
    · rw [Set.uIoc_of_le huv]; exact hIO u v huv
    · rw [Set.uIoc_of_ge hvu]; exact hIO v u hvu
  have htele : ∑ k ∈ Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ),
        ∫ x in (k : ℝ)..((k : ℝ) + 1), Fint x =
      ∫ x in ((Y / 4 : ℕ) : ℝ)..((2 * Y : ℕ) : ℝ), Fint x := by
    have haux : ∀ (a n : ℕ),
        ∑ k ∈ Finset.Ico (a : ℤ) ((a + n : ℕ) : ℤ), ∫ x in (k : ℝ)..((k : ℝ) + 1), Fint x =
          ∫ x in (a : ℝ)..((a + n : ℕ) : ℝ), Fint x := by
      intro a n
      induction n with
      | zero => simp
      | succ m ih =>
        have hset : Finset.Ico (a : ℤ) ((a + (m + 1) : ℕ) : ℤ) =
            insert ((a + m : ℕ) : ℤ) (Finset.Ico (a : ℤ) ((a + m : ℕ) : ℤ)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hset, Finset.sum_insert (by simp only [Finset.mem_Ico, not_and]; omega), ih]
        rw [add_comm]
        have hcast : (((a + m : ℕ) : ℤ) : ℝ) + 1 = ((a + (m + 1) : ℕ) : ℝ) := by push_cast; ring
        have hcast0 : (((a + m : ℕ) : ℤ) : ℝ) = ((a + m : ℕ) : ℝ) := by push_cast; ring
        rw [hcast, hcast0]
        exact intervalIntegral.integral_add_adjacent_intervals (hFint_ii _ _) (hFint_ii _ _)
    have hIcc_eq : Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ) =
        Finset.Ico ((Y / 4 : ℕ) : ℤ) ((Y / 4 + (2 * Y - Y / 4) : ℕ) : ℤ) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc_eq, haux (Y / 4) (2 * Y - Y / 4)]
    have hsum_nat : Y / 4 + (2 * Y - Y / 4) = 2 * Y := by omega
    rw [hsum_nat]
  have hint_le : ∫ x in ((Y / 4 : ℕ) : ℝ)..((2 * Y : ℕ) : ℝ), Fint x ≤
      ∫ x in ((Y : ℝ) / 8)..(2 * (Y : ℝ)), Fint x := by
    have hle1 : (Y : ℝ) / 8 ≤ ((Y / 4 : ℕ) : ℝ) := by
      have hnat : Y ≤ 8 * (Y / 4) := by omega
      have hR : (Y : ℝ) ≤ 8 * ((Y / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hcast2Y : ((2 * Y : ℕ) : ℝ) = 2 * (Y : ℝ) := by push_cast; ring
    rw [hcast2Y]
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hFint_ii ((Y : ℝ) / 8) ((Y / 4 : ℕ) : ℝ))
      (hFint_ii ((Y / 4 : ℕ) : ℝ) (2 * (Y : ℝ)))).symm
    rw [hsplit]
    have hnn : 0 ≤ ∫ x in ((Y : ℝ) / 8)..((Y / 4 : ℕ) : ℝ), Fint x :=
      intervalIntegral.integral_nonneg hle1 (fun x _ => sq_nonneg _)
    linarith
  have hcard_le : ((Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ)).card : ℝ) ≤ 2 * (Y : ℝ) := by
    have hcard : (Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ)).card ≤ 2 * Y := by
      rw [Int.card_Icc]; omega
    exact_mod_cast hcard
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (4 * (Y : ℝ) + 2) := by
    have h4Y : (4000 : ℝ) ≤ 4 * (Y : ℝ) + 2 := by
      have : (1000 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
      linarith
    have he : Real.exp 1 ≤ 4 * (Y : ℝ) + 2 := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hlogY_le : Real.log (Y : ℝ) ≤ Real.log (4 * (Y : ℝ) + 2) :=
    Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) (by
      have : (0 : ℝ) ≤ (Y : ℝ) := Nat.cast_nonneg Y; linarith)
  have hlogY_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y by omega))
  have hlogq_le : Real.log ((q : ℝ) + 2) ≤ Real.log (4 * (Y : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by
      have : (q : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hqY
      linarith)
  have hlogq_nn : 0 ≤ Real.log ((q : ℝ) + 2) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (q : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) q]
    exact this)
  have hpow26 : (Real.log (Y : ℝ)) ^ 2 ≤ (Real.log (4 * (Y : ℝ) + 2)) ^ 6 := by
    have h1 : (Real.log (Y : ℝ)) ^ 2 ≤ (Real.log (4 * (Y : ℝ) + 2)) ^ 2 :=
      pow_le_pow_left₀ hlogY_nn hlogY_le 2
    have h2 : (Real.log (4 * (Y : ℝ) + 2)) ^ 2 ≤ (Real.log (4 * (Y : ℝ) + 2)) ^ 6 := by
      have hsq1 : (1 : ℝ) ≤ (Real.log (4 * (Y : ℝ) + 2)) ^ 2 := by nlinarith
      have h4 : (1 : ℝ) ≤ (Real.log (4 * (Y : ℝ) + 2)) ^ 4 := by nlinarith
      have hpow6 : (Real.log (4 * (Y : ℝ) + 2)) ^ 6 =
          (Real.log (4 * (Y : ℝ) + 2)) ^ 2 * (Real.log (4 * (Y : ℝ) + 2)) ^ 4 := by ring
      rw [hpow6]; nlinarith
    exact h1.trans h2
  have hpowq6 : (Real.log ((q : ℝ) + 2) * (Real.log (4 * (Y : ℝ) + 2)) ^ 2) ^ 2 ≤
      (Real.log (4 * (Y : ℝ) + 2)) ^ 6 := by
    have h1 : (Real.log ((q : ℝ) + 2)) ^ 2 ≤ (Real.log (4 * (Y : ℝ) + 2)) ^ 2 :=
      pow_le_pow_left₀ hlogq_nn hlogq_le 2
    have hrew : (Real.log ((q : ℝ) + 2) * (Real.log (4 * (Y : ℝ) + 2)) ^ 2) ^ 2 =
        (Real.log ((q : ℝ) + 2)) ^ 2 * (Real.log (4 * (Y : ℝ) + 2)) ^ 4 := by ring
    rw [hrew]
    have h4 : (Real.log (4 * (Y : ℝ) + 2)) ^ 6 =
        (Real.log (4 * (Y : ℝ) + 2)) ^ 2 * (Real.log (4 * (Y : ℝ) + 2)) ^ 4 := by ring
    rw [h4]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hY_nn : (0 : ℝ) ≤ (Y : ℝ) := Nat.cast_nonneg Y
  have hterm1 : 2 * ∫ x in ((Y : ℝ) / 8)..(2 * (Y : ℝ)), Fint x ≤
      2 * C0 * (L : ℝ) * (Y : ℝ) * (Real.log (4 * (Y : ℝ) + 2)) ^ 6 := by
    have hP : ∫ x in ((Y : ℝ) / 8)..(2 * (Y : ℝ)), Fint x ≤ C0 * (L : ℝ) * (Y : ℝ) * (Real.log (Y : ℝ)) ^ 2 := hPrim
    have hmul : C0 * (L : ℝ) * (Y : ℝ) * (Real.log (Y : ℝ)) ^ 2 ≤
        C0 * (L : ℝ) * (Y : ℝ) * (Real.log (4 * (Y : ℝ) + 2)) ^ 6 :=
      mul_le_mul_of_nonneg_left hpow26 (by positivity)
    linarith
  have hterm2 : ((Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ)).card : ℝ) *
        (2 * (12 * Real.log (q + 2 : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 2) ^ 2) ≤
      1000 * (L : ℝ) * (Y : ℝ) * (Real.log (4 * (Y : ℝ) + 2)) ^ 6 := by
    have h2 : 2 * (12 * Real.log ((q : ℝ) + 2) * (Real.log (4 * (Y : ℝ) + 2)) ^ 2) ^ 2 =
        288 * (Real.log ((q : ℝ) + 2) * (Real.log (4 * (Y : ℝ) + 2)) ^ 2) ^ 2 := by ring
    have h3 : 2 * (12 * Real.log ((q : ℝ) + 2) * (Real.log (4 * (Y : ℝ) + 2)) ^ 2) ^ 2 ≤
        288 * (Real.log (4 * (Y : ℝ) + 2)) ^ 6 := by rw [h2]; nlinarith
    have h4 : ((Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ)).card : ℝ) *
          (2 * (12 * Real.log ((q : ℝ) + 2) * (Real.log (4 * (Y : ℝ) + 2)) ^ 2) ^ 2) ≤
        (2 * (Y : ℝ)) * (288 * (Real.log (4 * (Y : ℝ) + 2)) ^ 6) :=
      mul_le_mul hcard_le h3 (by positivity) (by positivity)
    have h5 : 576 * (Y : ℝ) * (Real.log (4 * (Y : ℝ) + 2)) ^ 6 ≤
        1000 * (L : ℝ) * (Y : ℝ) * (Real.log (4 * (Y : ℝ) + 2)) ^ 6 := by
      have hnn : 0 ≤ (Y : ℝ) * (Real.log (4 * (Y : ℝ) + 2)) ^ 6 := by positivity
      nlinarith
    linarith
  rw [htele] at hsum_step
  have hmid : 2 * ∫ x in ((Y / 4 : ℕ) : ℝ)..((2 * Y : ℕ) : ℝ), Fint x ≤
      2 * ∫ x in ((Y : ℝ) / 8)..(2 * (Y : ℝ)), Fint x := by linarith
  linarith
end
end Q311

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).

namespace Q311
open Finset
open scoped Classical
noncomputable section

variable {m : ℕ} [NeZero m]

def twistedWin (s : Finset ℕ) (w : ℕ → ℝ) (χ : DirichletCharacter ℂ m) : ℂ :=
  ∑ n ∈ s, (χ (n : ZMod m) * (w n : ℂ) - (if χ = 1 then (1 : ℂ) else 0))

def winErr (s : Finset ℕ) (w : ℕ → ℝ) (a : ZMod m) : ℝ :=
  (∑ n ∈ s.filter (fun n : ℕ => (n : ZMod m) = a), w n) - s.card / (m.totient : ℝ)

lemma winErr_sq (s : Finset ℕ) (w : ℕ → ℝ) (a : ZMod m) (ha : IsUnit a) :
    (m.totient : ℝ) * (winErr s w a)^2 ≤
      ∑ χ : DirichletCharacter ℂ m, ‖twistedWin s w χ‖ ^ 2 := by
  have hφ : 0 < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  have hm : (∑ χ : DirichletCharacter ℂ m,
      χ a⁻¹ * (if χ = 1 then (1 : ℂ) else 0)) = 1 := by
    have hi : IsUnit a⁻¹ := by
      obtain ⟨u, rfl⟩ := ha
      simp [ZMod.inv_coe_unit]
    simp [mul_ite, MulChar.one_apply hi]
  have hsum : (∑ χ : DirichletCharacter ℂ m, χ a⁻¹ * twistedWin s w χ) =
      (m.totient : ℂ) * (winErr s w a : ℂ) := by
    simp only [twistedWin, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrow (n : ℕ) : (∑ χ : DirichletCharacter ℂ m, χ a⁻¹ *
        (χ (n : ZMod m) * (w n : ℂ) - (if χ = 1 then (1 : ℂ) else 0))) =
        (if (n : ZMod m) = a then (m.totient : ℂ) * w n else 0) - 1 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hm, ← mul_assoc, ← Finset.sum_mul]
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
      by_cases he : a = (n : ZMod m)
      · simp only [ite_eq_left he, ite_eq_left he.symm]
      · simp only [ite_eq_right he, ite_eq_right (Ne.symm he),zero_mul]
    simp only [hrow, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    unfold winErr
    push_cast
    rw [mul_sub, mul_div_cancel₀ _ (show (m.totient : ℂ) ≠ 0 by exact_mod_cast hφ.ne')]
    simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  have hcard : ((Finset.univ : Finset (DirichletCharacter ℂ m)).card : ℝ) = m.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m]
  have hbound : (m.totient : ℝ) * |winErr s w a| ≤
      ∑ χ : DirichletCharacter ℂ m, ‖twistedWin s w χ‖ := by
    have h := norm_sum_le (Finset.univ : Finset (DirichletCharacter ℂ m))
      (fun χ => χ a⁻¹ * twistedWin s w χ)
    rw [hsum, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at h
    refine h.trans (Finset.sum_le_sum fun χ _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  have hsq := (pow_le_pow_left₀ (by positivity) hbound 2).trans
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun χ : DirichletCharacter ℂ m => ‖twistedWin s w χ‖))
  rw [hcard, mul_pow, sq_abs, sq (m.totient : ℝ), mul_assoc] at hsq
  exact (mul_le_mul_iff_right₀ hφ).mp hsq

lemma moving_win_energy {ι : Type*} (I : Finset ι) (s : ι → Finset ℕ) (w : ℕ → ℝ)
    (a : ι → ZMod m) (ha : ∀ i ∈ I, IsUnit (a i)) (B : ℝ)
    (hB : ∀ χ : DirichletCharacter ℂ m, ∑ i ∈ I, ‖twistedWin (s i) w χ‖ ^ 2 ≤ B) :
    ∑ i ∈ I, (winErr (s i) w (a i)) ^ 2 ≤ B := by
  have hφ : 0 < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  apply (mul_le_mul_iff_right₀ hφ).mp
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i hi => winErr_sq (s i) w (a i) (ha i hi))).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun χ _ => hB χ)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m]

end
end Q311

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).

namespace Q311
open Finset
open scoped Classical
lemma apShift {q r H : ℕ} [NeZero q] [NeZero (r * q)] (hr : 0 < r)
    (j : ℕ) (b : ℤ) (hb : 0 ≤ b - (r:ℤ) * (H+1)) (w : ℕ → ℝ) :
    let k := (b - (r:ℤ)*(H+1)).toNat
    (∑ t ∈ (Icc 1 H).filter (fun t : ℕ => (t : ZMod q) = j),
       w (b - (r:ℤ)*t).toNat) =
    (∑ n ∈ (Ioc k (k + r*H)).filter
      (fun n : ℕ => (n : ZMod (r*q)) = ((b - (r:ℤ)*j : ℤ) : ZMod (r*q))), w n) := by
  intro k
  have hrz : 0 < (r:ℤ) := by exact_mod_cast hr
  have hmod (t : ℕ) :
      ((b - (r:ℤ)*t : ℤ) : ZMod (r*q)) = ((b - (r:ℤ)*j : ℤ) : ZMod (r*q)) ↔
      (t:ZMod q) = j := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_mul,
      show b - (r:ℤ)*j - (b-(r:ℤ)*t) = (r:ℤ)*((t:ℤ)-j) by ring,
      mul_dvd_mul_iff_left hrz.ne', ← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp only [Int.cast_natCast, eq_comm]
  have hp (t : ℕ) (ht : t ∈ Icc 1 H) :
      b - (r:ℤ)*(H+1) < b - (r:ℤ)*t ∧ b - (r:ℤ)*t ≤ b - r := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp ht
    have hl' : (1:ℤ) ≤ t := by exact_mod_cast hl
    have hu' : (t:ℤ) ≤ H := by exact_mod_cast hu
    constructor <;> nlinarith
  have hk : (k:ℤ) = b - (r:ℤ)*(H+1) := Int.toNat_of_nonneg hb
  have hkr : ((k+r*H:ℕ):ℤ) = b - r := by push_cast; rw [hk]; ring
  refine Finset.sum_bij (fun t _ => (b - (r:ℤ)*t).toNat) ?_ ?_ ?_ (by intros; rfl)
  · intro t ht
    obtain ⟨ht,hc⟩ := mem_filter.mp ht
    obtain ⟨hl,hu⟩ := hp t ht
    have he := Int.toNat_of_nonneg (hb.trans hl.le)
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [← Int.cast_natCast, he, hmod]
    exact hc
  · intro t ht s hs he
    have ht' := Int.toNat_of_nonneg (hb.trans (hp t (mem_filter.mp ht).1).1.le)
    have hs' := Int.toNat_of_nonneg (hb.trans (hp s (mem_filter.mp hs).1).1.le)
    have hsame : (r:ℤ)*t = (r:ℤ)*s := by omega
    exact_mod_cast (mul_left_cancel₀ hrz.ne' hsame)
  · intro n hn
    obtain ⟨hni,hc⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hni
    rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_mul] at hc
    have hd : (r:ℤ) ∣ b - n := by
      have h1 := (dvd_mul_right (r:ℤ) (q:ℤ)).trans hc
      rw [show b-(n:ℤ) = b-(r:ℤ)*j-n + (r:ℤ)*j by ring]
      exact dvd_add h1 (dvd_mul_right _ _)
    obtain ⟨t, ht⟩ := hd
    have h1 : (r:ℤ) ≤ (r:ℤ)*t := by omega
    have h2 : (r:ℤ)*t < (r:ℤ)*(H+1) := by omega
    have ht1 : 1 ≤ t := (mul_le_mul_iff_right₀ hrz).mp (by simpa using h1)
    have ht2 := (mul_lt_mul_iff_right₀ hrz).mp h2
    have he : b - (r:ℤ)*(t.toNat:ℤ) = n := by rw [Int.toNat_of_nonneg (by omega)]; omega
    refine ⟨t.toNat, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by rw [he]; simp⟩
    rw [← hmod, he, ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_mul]
    exact hc
end Q311

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).

namespace Q311
open Finset
open scoped Classical
noncomputable section

variable {m : ℕ} [NeZero m]

def charWindow (X H : ℕ) (k : ℤ) : Finset ℕ :=
  (Finset.Icc 1 (4 * X)).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + (H : ℤ))

lemma charWindow_eq {X H : ℕ} {k : ℤ}
    (hk : k ∈ Finset.Icc ((X / 4 : ℕ) : ℤ) ((2 * X - 1 : ℕ) : ℤ))
    (hH : H ≤ X / 100) :
    charWindow X H k = Finset.Ioc k.toNat (k.toNat + H) := by
  rw [Finset.mem_Icc] at hk
  ext n
  simp only [charWindow, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  omega

lemma shiftedSelberg {ι : Type*} (I : Finset ι) (X H : ℕ) (w : ℕ → ℝ)
    (k : ι → ℤ) (a : ι → ZMod m) (hH : H ≤ X / 100)
    (ha : ∀ i ∈ I, IsUnit (a i)) (hk : Set.InjOn k I)
    (hr : ∀ i ∈ I, k i ∈ Finset.Icc ((X / 4 : ℕ) : ℤ) ((2 * X - 1 : ℕ) : ℤ))
    (B : ℝ) (hB : ∀ χ : DirichletCharacter ℂ m,
      ∑ j ∈ Finset.Icc ((X / 4 : ℕ) : ℤ) ((2 * X - 1 : ℕ) : ℤ),
        ‖∑ n ∈ (Finset.Icc 1 (4 * X)).filter (fun n : ℕ => j < (n : ℤ) ∧ (n : ℤ) ≤ j + (H : ℤ)),
          (χ (n : ZMod m) * (w n : ℂ) - (if χ = 1 then (1 : ℂ) else 0))‖ ^ 2 ≤ B) :
    ∑ i ∈ I, ((∑ n ∈ (Finset.Ioc (k i).toNat ((k i).toNat + H)).filter
      (fun n : ℕ => (n : ZMod m) = a i), w n) - (H:ℝ)/m.totient)^2 ≤ B := by
  have hE := moving_win_energy I (fun i => charWindow X H (k i)) w a ha B
  have hch (χ : DirichletCharacter ℂ m) :
      ∑ i ∈ I, ‖twistedWin (charWindow X H (k i)) w χ‖^2 ≤ B := by
    have hsub : I.image k ⊆ Finset.Icc ((X / 4 : ℕ) : ℤ) ((2 * X - 1 : ℕ) : ℤ) := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact hr i hi
    have hle : (∑ j ∈ I.image k, ‖twistedWin (charWindow X H j) w χ‖ ^ 2) ≤ B := by
      refine le_trans ?_ (hB χ)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    rwa [Finset.sum_image hk] at hle
  refine le_trans (le_of_eq ?_) (hE hch)
  apply Finset.sum_congr rfl
  intro i hi
  simp only [winErr, charWindow_eq (hr i hi) hH, Nat.card_Ioc, Nat.add_sub_cancel_left]

end
end Q311

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).

namespace Q311
open Finset
open scoped Classical
noncomputable section

variable {ι : Type*} {q r H X : ℕ} [NeZero q] [NeZero (r * q)]

lemma progressionEnergy (I : Finset ι) (hr : 0 < r) (j : ℕ) (b : ι → ℤ)
    (w : ℕ → ℝ) (hb : ∀ i ∈ I, 0 ≤ b i - (r:ℤ)*(H+1)) (hi : Set.InjOn b I)
    (ha : ∀ i ∈ I, IsUnit ((b i - (r:ℤ)*j : ℤ) : ZMod (r*q)))
    (hH : r * H ≤ X / 100)
    (hc : ∀ i ∈ I, b i - (r:ℤ)*(H+1) ∈
      Finset.Icc ((X / 4 : ℕ) : ℤ) ((2 * X - 1 : ℕ) : ℤ))
    (B : ℝ) (hB : ∀ χ : DirichletCharacter ℂ (r*q),
      ∑ j ∈ Finset.Icc ((X / 4 : ℕ) : ℤ) ((2 * X - 1 : ℕ) : ℤ),
        ‖∑ n ∈ charWindow X (r*H) j,
          (χ (n : ZMod (r*q)) * (w n : ℂ) - (if χ = 1 then (1 : ℂ) else 0))‖ ^ 2 ≤ B) :
    ∑ i ∈ I, ((∑ t ∈ (Icc 1 H).filter (fun t : ℕ => (t : ZMod q) = j),
       w (b i - (r:ℤ)*t).toNat) - (↑(r*H) : ℝ)/(r*q).totient)^2 ≤ B := by
  let k := fun i => b i - (r:ℤ)*(H+1)
  let a := fun i => ((b i - (r:ℤ)*j : ℤ) : ZMod (r*q))
  have hk : Set.InjOn k I := by
    intro i hi' l hl' hil
    apply hi hi' hl'
    exact sub_left_inj.mp hil
  refine le_trans (le_of_eq ?_) (shiftedSelberg I X (r*H) w k a hH ha hk hc B hB)
  apply Finset.sum_congr rfl
  intro i hi'
  rw [apShift hr j (b i) (hb i hi') w]

lemma weightedError (I : Finset ι) (g : ι → ℂ) (e : ι → ℝ) (B : ℝ)
    (hB : ∑ i ∈ I, (e i)^2 ≤ B) :
    ‖∑ i ∈ I, g i * (e i : ℂ)‖^2 ≤ (∑ i ∈ I, ‖g i‖^2) * B := by
  have ht := norm_sum_le I (fun i => g i * (e i : ℂ))
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at ht
  have hs := Finset.sum_mul_sq_le_sq_mul_sq I (fun i => ‖g i‖) (fun i => |e i|)
  simp only [sq_abs] at hs
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    (hs.trans (mul_le_mul_of_nonneg_left hB (by positivity)))
end
end Q311

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).

namespace Q311
open Finset

def selbergScale (D N : ℕ) := 11 * (D*N) / 4

lemma scale_left (D N : ℕ) : D*N ≤ selbergScale D N := by
  unfold selbergScale
  omega

lemma scale_right (D N : ℕ) : selbergScale D N ≤ 3*(D*N) := by
  unfold selbergScale
  omega

lemma shift_range {D N r H : ℕ} {c n : ℤ}
    (h0 : 1000 ≤ D*N) (hc : 100*c.natAbs ≤ D*N)
    (hh : 100*(r*(H+1)) ≤ D*N)
    (hn : 3*(N:ℤ) ≤ 4*n) (hn' : n ≤ 5*N) :
    c + D*n - (r:ℤ)*(H+1) ∈
        Icc ((selbergScale D N / 4 : ℕ) : ℤ) ((2 * selbergScale D N - 1 : ℕ) : ℤ) := by
  have hlo : 3*↑(D*N : ℕ) ≤ 4*((D:ℤ)*n) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hn (Int.natCast_nonneg D)]
  have hhi : (D:ℤ)*n ≤ 5*↑(D*N : ℕ) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hn' (Int.natCast_nonneg D)]
  have hre : 100 * ((r:ℤ)*(H+1)) ≤ ↑(D*N : ℕ) := by exact_mod_cast hh
  have hnn : 0 ≤ (r:ℤ)*(H+1) := by positivity
  unfold selbergScale
  rw [Finset.mem_Icc]
  omega

lemma base_inj {D : ℕ} (hD : 0 < D) (c : ℤ) :
    Function.Injective (fun n : ℤ => c + (D:ℤ)*n) := by
  intro n n' h
  exact mul_left_cancel₀ (show (D:ℤ) ≠ 0 by omega) (add_left_cancel h)

end Q311

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).
-- Short character sums adapted from goldbach-proofs 7e36bd867,
-- SingleNGeneral2sEnergyGrh (SelbergExplicitCore, SelbergGrhMeanSquare) and
-- alexivy, KcOmegaVeryShortAsymptotic (MinorArcsChar, MinorArcs).

namespace Q311
open Finset
open scoped Classical
noncomputable section

theorem shortProgressionMoment :
    ∃ C : ℝ, 0 < C ∧ ∀ (r q : ℕ) [NeZero q] [NeZero (r*q)] (H X j : ℕ)
      (I : Finset ℕ) (b : ℕ → ℤ), 0 < r → 1000 ≤ X → r*q ≤ X → 1 ≤ r*H →
      r*H ≤ X / 100 → Set.InjOn b I →
      (∀ i ∈ I, IsUnit ((b i - (r:ℤ)*j : ℤ) : ZMod (r*q))) →
      (∀ i ∈ I, b i - (r:ℤ)*(H+1) ∈
        Finset.Icc ((X / 4 : ℕ) : ℤ) ((2 * X - 1 : ℕ) : ℤ)) →
      ∑ i ∈ I, ((∑ t ∈ (Icc 1 H).filter (fun t : ℕ => (t : ZMod q) = j),
        ArithmeticFunction.vonMangoldt (b i - (r:ℤ)*t).toNat) -
          (↑(r*H) : ℝ)/(r*q).totient)^2 ≤
        C * (↑(r*H) : ℝ) * X * (Real.log (4 * X + 2 : ℝ)) ^ 6 := by
  obtain ⟨C,hC,hS⟩ := selberg_imprimitive_discrete_L2 (New.zeros_on_line New.grh)
  refine ⟨C,hC,?_⟩
  intro r q _ _ H X j I b hr hX hq h1 hH hi ha hc
  have hb (i) (h : i ∈ I) : 0 ≤ b i - (r:ℤ)*(H+1) :=
    (Int.natCast_nonneg _).trans (Finset.mem_Icc.mp (hc i h)).1
  exact progressionEnergy I hr j b ArithmeticFunction.vonMangoldt hb hi ha hH hc _
    (fun χ => hS (r*q) χ X (r*H) hX hq h1 hH)

theorem shortProgressionMoment_window :
    ∃ C : ℝ, 0 < C ∧ ∀ (D r q : ℕ) [NeZero q] [NeZero (r*q)] (c : ℤ)
      (N H j : ℕ) (I : Finset ℕ), 0 < D → 0 < r → 0 < H → 1000 ≤ D*N →
      100*c.natAbs ≤ D*N → 100*(r*(H+1)) ≤ D*N → r*q ≤ D*N →
      (∀ i ∈ I, IsUnit ((c + (D:ℤ)*(i:ℤ) - (r:ℤ)*j : ℤ) : ZMod (r*q))) →
      (∀ i ∈ I, 3*(N:ℤ) ≤ 4*(i:ℤ) ∧ (i:ℤ) ≤ 5*(N:ℤ)) →
      ∑ i ∈ I, ((∑ t ∈ (Icc 1 H).filter (fun t : ℕ => (t : ZMod q) = j),
        ArithmeticFunction.vonMangoldt (c + (D:ℤ)*(i:ℤ) - (r:ℤ)*t).toNat) -
          (↑(r*H) : ℝ)/(r*q).totient)^2 ≤
        C * (↑(r*H) : ℝ) * (selbergScale D N : ℝ) *
          (Real.log (4 * (selbergScale D N : ℝ) + 2)) ^ 6 := by
  obtain ⟨C,hC,hS⟩ := shortProgressionMoment
  refine ⟨C,hC,?_⟩
  intro D r q _ _ c N H j I hD hr hH hX hc hh hq ha hu
  have hL := scale_left D N
  have hHr : 1 ≤ r * H := Nat.mul_pos hr hH
  have hbig : r * H ≤ selbergScale D N / 100 := by rw [Nat.mul_add, Nat.mul_one] at hh; omega
  exact hS r q H (selbergScale D N) j I (fun i => c+(D:ℤ)*(i:ℤ))
    hr (hX.trans hL) (hq.trans hL) hHr hbig ((base_inj hD c).comp (Nat.cast_injective (R := ℤ))).injOn ha
    (fun i hi => shift_range hX hc hh (hu i hi).1 (hu i hi).2)

end
end Q311

end
