import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.TypeII
import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.Progressions

/-
Adapted under Apache-2.0 from caciniep (CacinieP), CGandGameEngineLearner/goldbach-proofs.
lean/Conjectures/SieveParity/FordDivisorParityGrhClosure.lean
Commit bd297fbee6b2212a0535985d0d03c57621402c22.
Changes include splitting out the required lemmas into a new namespace for the window problem.
The one-dimensional sieve is adapted for all window lengths above a fixed power of H.
The reciprocal bound and the count over ordered windows use this uniform estimate.
-/

open scoped BigOperators Classical

namespace ShiftedPrimeWindow

open Finset
noncomputable section

abbrev blocks (ρ : ℝ) (H : ℕ) : ℕ :=
  ⌊(1 / 2 - ρ / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊

abbrev Avoid (P : Finset ℕ) (n : ℕ) : Prop := ∀ q ∈ P, ¬ q ∣ n

def avoidWindow (H : ℕ) (x Δ : ℝ) (P : Finset ℕ) : Finset ℕ :=
  (window H x Δ).filter (Avoid P)

def countConst (K : ℕ) : ℝ := 2 * (Real.exp (3 * (K : ℝ) + 4) + 3) + 1

set_option maxHeartbeats 4000000 in
lemma countConst_pos (K : ℕ) : 0 < countConst K := by
  unfold countConst
  positivity

set_option maxHeartbeats 4000000 in
lemma count_avoid {b K H : ℕ} {η ε' : ℝ} (hb : 1 ≤ b)
    (hε'0 : 0 < ε') (hε'1 : ε' < 1) (ht : ExcThresholds b K η ε' H)
    (S : Finset ℕ) (hS_sub : S ⊆ range (blocks ε' H)) (hS_lt : S.card < 3 * K)
    (T : ℝ) (hT : 1 ≤ T)
    (hsize : (H : ℝ) ^ (1 / (4 * (b : ℝ))) * (Real.log H) ^ 2 ≤ T) :
    (((Ioo 0 (⌊T⌋₊ + 1)).filter (Avoid (prPS ε' H (blocks ε' H) S))).card : ℝ) ≤
      countConst K * T / (Real.log H) ^ (1 / 2 - ε' / 4) := by
  let L := Real.log (H : ℝ)
  let B := blocks ε' H
  let P₂ := prPS ε' H B S
  let r := ⌈10 * Real.log L⌉₊
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hLpos : 0 < L := by linarith [ht.hL100]
  have hll_pos : 0 < Real.log L := by linarith [ht.hll40]
  have hP2_prime : ∀ q ∈ P₂, Nat.Prime q := fun q hq => by
    rcases Finset.mem_biUnion.mp hq with ⟨_, _, hqj⟩
    exact (Finset.mem_filter.mp hqj).2.1
  have hP2_harm := prPS_harmonic_bounds_exc hε'0 hε'1 ht S hS_sub hS_lt
  dsimp only at hP2_harm
  set Λ₂ : ℝ := ∑ q ∈ P₂, (1 : ℝ) / (q : ℝ)
  have hΛ₂_nn : 0 ≤ Λ₂ := Finset.sum_nonneg fun q hq => by
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hP2_prime q hq).pos
    positivity
  have h5Λ₂ : 5 * Λ₂ ≤ (2 * r : ℝ) := by
    have hr_ge : 10 * Real.log L ≤ (r : ℝ) := Nat.le_ceil _
    have hll40 := ht.hll40
    have hP2u := hP2_harm.2
    nlinarith
  have htail₂ : (∑ j ∈ Finset.Ioc (2 * r) P₂.card, Λ₂ ^ j / (j.factorial : ℝ)) ≤ 3 / L ^ (10 : ℕ) :=
    (tail_series_bound Λ₂ r P₂.card hΛ₂_nn h5Λ₂).trans ht.hbrun_tail
  have hP2_card_le : (P₂.card : ℝ) ≤ Real.exp (L / (100 * (b : ℝ) * Real.log L)) := by
    set z_p := Real.exp (L / (100 * (b : ℝ) * Real.log L))
    have hsub : P₂ ⊆ Finset.Icc 1 ⌊z_p⌋₊ := by
      intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨j, hj, hqj⟩
      have hjB : j < B := Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
      rcases Finset.mem_filter.mp hqj with ⟨hIoc, hqP, _⟩
      have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hjB.le
      have hhi : q ≤ ⌊z_p⌋₊ := (Finset.mem_Ioc.mp hIoc).2.trans
        (Nat.floor_mono (Real.exp_le_exp.mpr (by
          have h1 := ht.hPS_le_zp
          have hu_nn : 0 ≤ L ^ (ε' / 8) := by positivity
          nlinarith)))
      exact Finset.mem_Icc.mpr ⟨hqP.pos, hhi⟩
    have hc : P₂.card ≤ ⌊z_p⌋₊ := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.exp_pos _).le)
  have hrem₂ : 2 * (∑ j ∈ Finset.range (2 * r + 1), (P₂.card : ℝ) ^ j) ≤ (H : ℝ) ^ (1 / (4 * (b : ℝ))) := by
    set z_p := Real.exp (L / (100 * (b : ℝ) * Real.log L))
    have hbase1 : 1 ≤ 2 * z_p := by
      have := Real.one_le_exp (show 0 ≤ L / (100 * (b : ℝ) * Real.log L) by positivity)
      dsimp only [z_p]; linarith
    have hsum_le : (∑ j ∈ Finset.range (2 * r + 1), (P₂.card : ℝ) ^ j) ≤
        (2 * (r : ℝ) + 1) * (2 * z_p) ^ (2 * r) := by
      calc ∑ j ∈ Finset.range (2 * r + 1), (P₂.card : ℝ) ^ j
          ≤ ∑ _j ∈ Finset.range (2 * r + 1), (2 * z_p) ^ (2 * r) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjle : j ≤ 2 * r := by have := Finset.mem_range.mp hj; omega
            exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [hP2_card_le, Real.exp_pos (L / (100 * (b : ℝ) * Real.log L))]) j).trans
              (pow_le_pow_right₀ hbase1 hjle)
        _ = ((2 * r + 1 : ℕ) : ℝ) * (2 * z_p) ^ (2 * r) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (2 * (r : ℝ) + 1) * (2 * z_p) ^ (2 * r) := by push_cast; ring
    have h2m := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 2)
    have hbr := ht.hbrun_rem
    exact h2m.trans hbr
  have hexp₂ : Real.exp (-Λ₂) ≤ Real.exp (3 * (K : ℝ) + 4) / L ^ (1 / 2 - ε' / 4) := by
    calc Real.exp (-Λ₂)
        ≤ Real.exp ((3 * (K : ℝ) + 4) - (1 / 2 - ε' / 4) * Real.log L) :=
          Real.exp_le_exp.mpr (by linarith [hP2_harm.1])
      _ = Real.exp (3 * (K : ℝ) + 4) / Real.exp ((1 / 2 - ε' / 4) * Real.log L) := Real.exp_sub _ _
      _ = Real.exp (3 * (K : ℝ) + 4) / L ^ (1 / 2 - ε' / 4) := by
          rw [Real.rpow_def_of_pos hLpos, mul_comm (1 / 2 - ε' / 4) (Real.log L)]
  have htail_le : 3 / L ^ (10 : ℕ) ≤ 3 / L ^ (1 / 2 - ε' / 4) := by
    refine div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hLpos _) ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [ht.hL100]) (by norm_num; linarith)
  let X := ⌊T⌋₊ + 1
  let a : ℝ := 1 / 2 - ε' / 4
  have hX : (X : ℝ) ≤ 2 * T := by
    unfold X
    push_cast
    linarith [Nat.floor_le (show 0 ≤ T by linarith)]
  have hpow : L ^ a ≤ L ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [ht.hL100]) (by unfold a; linarith)
  have hrem := hrem₂.trans ((le_div_iff₀ (Real.rpow_pos_of_pos hLpos a)).mpr
    ((mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (Nat.cast_nonneg H) _)).trans hsize))
  have hsum := brun_pure_sieve_1d X r P₂ hP2_prime
  dsimp only at hsum
  refine hsum.trans ?_
  refine (add_le_add (add_le_add
    (mul_le_mul hX hexp₂ (Real.exp_pos _).le (by linarith))
    (mul_le_mul hX (htail₂.trans htail_le) (sum_nonneg fun _ _ =>
      div_nonneg (pow_nonneg hΛ₂_nn _) (Nat.cast_nonneg _)) (by linarith))) hrem).trans ?_
  unfold countConst
  dsimp only [L, a]
  exact le_of_eq (by ring)

set_option maxHeartbeats 4000000 in
lemma dyadic_avoid (P : Finset ℕ) (x G : ℝ) (hx : 0 < x)
    (hc : ∀ T ≥ x, (((Ioo 0 (⌊T⌋₊ + 1)).filter (Avoid P)).card : ℝ) ≤ G * T)
    (N : ℕ) (s : Finset ℕ) (hs : ∀ n ∈ s, x ≤ n ∧ (n : ℝ) ≤ x * 2 ^ N ∧ Avoid P n) :
    ∑ n ∈ s, (1 : ℝ) / n ≤ ((N : ℝ) + 1) * (2 * G) := by
  have step : ∀ y ≥ x, ∀ t : Finset ℕ, (∀ n ∈ t, y ≤ n ∧ (n : ℝ) ≤ y * 2 ∧ Avoid P n) →
      ∑ n ∈ t, (1 : ℝ) / n ≤ 2 * G := by
    intro y hy t ht
    have hyp := hx.trans_le hy
    have hsub : t ⊆ (Ioo 0 (⌊y * 2⌋₊ + 1)).filter (Avoid P) := by
      intro n hn
      rcases ht n hn with ⟨hnl,hnu,ha⟩
      exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by exact_mod_cast hyp.trans_le hnl,
        Nat.lt_succ_of_le (Nat.le_floor hnu)⟩,ha⟩
    have hn : (t.card : ℝ) ≤ G * (y * 2) :=
      (Nat.cast_le.mpr (card_le_card hsub)).trans (hc (y * 2) (by linarith))
    calc ∑ n ∈ t, (1 : ℝ) / n
        ≤ ∑ _n ∈ t, (1 : ℝ) / y :=
          sum_le_sum fun n hn => one_div_le_one_div_of_le hyp (ht n hn).1
      _ = (t.card : ℝ) / y := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * G := (div_le_iff₀ hyp).mpr (by linarith)
  induction N generalizing s with
  | zero =>
    rw [Nat.cast_zero, zero_add, one_mul]
    refine step x le_rfl s fun n hn => ?_
    rcases hs n hn with ⟨hl,hu,ha⟩
    rw [pow_zero, mul_one] at hu
    exact ⟨hl,by linarith,ha⟩
  | succ N ih =>
    let y := x * 2 ^ N
    have hxy : x ≤ y := le_mul_of_one_le_right hx.le (one_le_pow₀ (by norm_num))
    rw [← sum_filter_add_sum_filter_not s (fun n => (n : ℝ) ≤ y)]
    refine (add_le_add (ih _ ?_) (step y hxy _ ?_)).trans (le_of_eq ?_)
    · intro n hn
      rcases mem_filter.mp hn with ⟨hn,hu⟩
      exact ⟨(hs n hn).1,hu,(hs n hn).2.2⟩
    · intro n hn
      rcases mem_filter.mp hn with ⟨hn,hl⟩
      have hu := (hs n hn).2.1
      rw [pow_succ, ← mul_assoc] at hu
      exact ⟨le_of_not_ge hl,hu,(hs n hn).2.2⟩
    · push_cast
      ring

def harmConst (K : ℕ) : ℝ := (1 / Real.log 2 + 2) * (2 * countConst K)

set_option maxHeartbeats 4000000 in
lemma harmConst_pos (K : ℕ) : 0 < harmConst K := by
  have := countConst_pos K
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold harmConst
  positivity

set_option maxHeartbeats 4000000 in
lemma harm_avoid {b K H : ℕ} {η ρ : ℝ} (hb : 1 ≤ b)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht : ExcThresholds b K η ρ H)
    (S : Finset ℕ) (hS : S ⊆ range (blocks ρ H)) (hSK : S.card < 3 * K)
    (x Δ : ℝ) (hx : 1 ≤ x) (hΔ : 2 ≤ Δ)
    (hsize : (H : ℝ) ^ (1 / (4 * (b : ℝ))) * (Real.log H) ^ 2 ≤ x) :
    ∑ n ∈ avoidWindow H x Δ (prPS ρ H (blocks ρ H) S), (1 : ℝ) / n ≤
      harmConst K * max 1 (Real.log Δ) / (Real.log H) ^ (1 / 2 - ρ / 4) := by
  let N := ⌈Real.log Δ / Real.log 2⌉₊
  let R := max 1 (Real.log Δ)
  let G := countConst K / (Real.log H) ^ (1 / 2 - ρ / 4)
  let P := prPS ρ H (blocks ρ H) S
  have hL : 0 < Real.log H := by linarith [ht.hL100]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN : Δ ≤ (2 : ℝ) ^ N := by
    rw [← Real.log_le_log_iff (by linarith : 0 < Δ) (by positivity), Real.log_pow]
    exact (div_le_iff₀ h2).mp (Nat.le_ceil _)
  have hu : (N : ℝ) + 1 ≤ (1 / Real.log 2 + 2) * R := by
    have h1 : 0 ≤ Real.log Δ := Real.log_nonneg (by linarith)
    have hc : (N : ℝ) < Real.log Δ / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hR : Real.log Δ / Real.log 2 ≤ R / Real.log 2 :=
      div_le_div_of_nonneg_right (le_max_right _ _) h2.le
    have hR1 : 1 ≤ R := le_max_left _ _
    rw [show (1 / Real.log 2 + 2) * R = R / Real.log 2 + 2 * R by ring]
    linarith
  have hc : ∀ T ≥ x, (((Ioo 0 (⌊T⌋₊ + 1)).filter (Avoid P)).card : ℝ) ≤ G * T := by
    intro T hT
    refine (count_avoid hb hρ0 hρ1 ht S hS hSK T (hx.trans hT) (hsize.trans hT)).trans ?_
    unfold G
    exact le_of_eq (by ring)
  have hG : 0 ≤ G := div_nonneg (countConst_pos K).le (Real.rpow_nonneg hL.le _)
  refine (dyadic_avoid P x G (by linarith) hc N _ ?_).trans
    ((mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 2 * G)).trans (le_of_eq ?_))
  · intro n hn
    rcases mem_filter.mp hn with ⟨hn,ha⟩
    have h := (mem_window.mp hn).2
    exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left hN (by linarith)),ha⟩
  · unfold G R harmConst
    ring

/- The exponential factor in the simultaneous sieve costs at most log log H.
   Split its prime divisors at log H and use divisibility for the upper range. -/
set_option maxHeartbeats 4000000 in
lemma wExp_loglog (D H : ℕ) (hd : D ≤ H) (hL : 100 ≤ Real.log H)
    (hu : 40 ≤ Real.log (Real.log H)) :
    wExp D ≤ Real.exp 31 * Real.log (Real.log H) := by
  let L := Real.log (H : ℝ)
  have hl : 0 < L := by linarith
  have hu1 : 1 ≤ Real.log L := by linarith
  have hn : 4 ≤ ⌊L⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hsmall : (∑ p ∈ D.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ L),
      (1 : ℝ) / p) ≤ Real.log (Real.log L) + 30 := by
    have hsub : D.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ L) ⊆
        (Icc 1 ⌊L⌋₊).filter Nat.Prime := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hp,hlp⟩
      have hpr := Nat.prime_of_mem_primeFactors hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,Nat.le_floor hlp⟩,hpr⟩
    have hn1 : (1 : ℝ) < ⌊L⌋₊ := by exact_mod_cast (show 1 < ⌊L⌋₊ by omega)
    refine (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / p) hsub (fun _ _ _ => by positivity)).trans
      ((reciprocal_prime_sum_Icc_bounds _ hn).2.trans ?_)
    exact add_le_add_left (Real.log_le_log (Real.log_pos hn1)
      (Real.log_le_log (by linarith) (Nat.floor_le hl.le))) _
  have hlarge : (∑ p ∈ D.primeFactors.filter (fun p : ℕ => ¬(p : ℝ) ≤ L),
      (1 : ℝ) / p) ≤ 1 := by
    by_cases hd4 : 4 ≤ D
    · have hsub : D.primeFactors.filter (fun p : ℕ => ¬(p : ℝ) ≤ L) ⊆
          (Icc 1 D).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ D ∧ Real.exp (Real.log L) < (p : ℝ)) := by
        intro p hp
        rcases mem_filter.mp hp with ⟨hp,hlp⟩
        have hpr := Nat.prime_of_mem_primeFactors hp
        rw [Real.exp_log hl]
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,Nat.le_of_mem_primeFactors hp⟩,hpr,
          Nat.dvd_of_mem_primeFactors hp,lt_of_not_ge hlp⟩
      refine (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / p) hsub (fun _ _ _ => by positivity)).trans
        ((excised_primes_sum_le D hd4 (Real.log L) hu1).trans ?_)
      rw [Real.exp_neg, Real.exp_log hl, ← div_eq_mul_inv, div_le_iff₀ hl, one_mul,
        div_le_iff₀ (show 0 < Real.log L by linarith)]
      have hd0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
      exact (Real.log_le_log hd0 (Nat.cast_le.mpr hd)).trans (le_mul_of_one_le_right hl.le hu1)
    · rw [filter_eq_empty_iff.mpr (show ∀ p ∈ D.primeFactors, ¬¬(p : ℝ) ≤ L from by
          intro p hp
          have hle : (p : ℝ) ≤ 4 := by exact_mod_cast (Nat.le_of_mem_primeFactors hp).trans (le_of_not_ge hd4)
          exact not_not.mpr (by linarith)), sum_empty]
      norm_num
  have hsum : (∑ p ∈ D.primeFactors, (1 : ℝ) / p) ≤ 31 + Real.log (Real.log L) := by
    rw [← sum_filter_add_sum_filter_not _ (fun p : ℕ => (p : ℝ) ≤ L)]
    linarith
  rw [wExp, ← Real.exp_sum]
  refine (Real.exp_le_exp.mpr hsum).trans (le_of_eq ?_)
  rw [Real.exp_add, Real.exp_log (show 0 < Real.log L by linarith)]

set_option maxHeartbeats 4000000 in
lemma compare_final_window (D H : ℕ) (x Δ : ℝ) (P : Finset ℕ) (Z : ℕ) (hd : 1 ≤ D) :
    let Q := (Icc 1 Z).filter (fun q => Nat.Prime q ∧ ¬ q ∣ D)
    ((avoidWindow H x Δ P).filter (fun m => D * m < H ∧ (H - D * m).Prime)).card ≤
      ((Ioo 0 ((H - 1) / D + 1)).filter (fun m =>
        ∀ q ∈ Q, ¬ (q ∣ (H - D * m) ∨ (q ∈ P ∧ q ∣ m)))).card + Z := by
  intro Q
  let T := (avoidWindow H x Δ P).filter (fun m => D * m < H ∧ (H - D * m).Prime)
  rw [← card_filter_add_card_filter_not (s := T) (fun m => Z < H - D * m)]
  refine Nat.add_le_add (card_le_card ?_) ?_
  · intro m hm
    rcases mem_filter.mp hm with ⟨hm,hbig⟩
    rcases mem_filter.mp hm with ⟨hm,hlt,hpr⟩
    rcases mem_filter.mp hm with ⟨hm,ha⟩
    refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨(mem_window.mp hm).1.1,?_⟩,?_⟩
    · refine Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr ?_)
      rw [Nat.mul_comm]
      omega
    · intro q hq hbad
      rcases mem_filter.mp hq with ⟨hq,hqp,_⟩
      rcases hbad with hqdiv | ⟨hP,hqm⟩
      · have he := ((Nat.dvd_prime hpr).mp hqdiv).resolve_left hqp.ne_one
        have hz := (mem_Icc.mp hq).2
        omega
      · exact ha q hP hqm
  · have hcard : (Icc 1 Z).card = Z := by rw [Nat.card_Icc]; omega
    refine le_trans ?_ hcard.le
    refine card_le_card_of_injOn (fun m => H - D * m) ?_ ?_
    · intro m hm
      rcases mem_filter.mp hm with ⟨hm,hle⟩
      have hpr := (mem_filter.mp hm).2.2
      exact mem_Icc.mpr ⟨hpr.pos,le_of_not_gt hle⟩
    · intro m hm n hn he
      have hm1 := (mem_filter.mp (mem_filter.mp hm).1).2.1
      have hn1 := (mem_filter.mp (mem_filter.mp hn).1).2.1
      dsimp at he
      exact Nat.eq_of_mul_eq_mul_left hd (by omega)

def lastConst (b K : ℕ) : ℝ :=
  (400 * (b : ℝ) * Real.exp (3 * (K : ℝ) + 34) + 6) * Real.exp 31 + 2

set_option maxHeartbeats 4000000 in
lemma lastConst_pos (b K : ℕ) : 0 < lastConst b K := by
  unfold lastConst
  positivity

set_option maxHeartbeats 4000000 in
lemma last_avoid {b K H : ℕ} {η ρ : ℝ} (hb : 1 ≤ b)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht : ExcThresholds b K η ρ H)
    (S : Finset ℕ) (hS : S ⊆ range (blocks ρ H)) (hSK : S.card < 3 * K)
    (x Δ : ℝ) (hsize : (H : ℝ) ^ (1 / (4 * (b : ℝ))) * (Real.log H) ^ 2 ≤ x)
    (D : ℕ) (hd : 1 ≤ D) (ha : Avoid (prPS ρ H (blocks ρ H) S) D) :
    let L := Real.log (H : ℝ)
    let P := prPS ρ H (blocks ρ H) S
    (((avoidWindow H x Δ P).filter (fun m => D * m < H ∧ (H - D * m).Prime)).card : ℝ) ≤
      lastConst b K * H * (Real.log L) ^ 2 / (L * L ^ (1 / 2 - ρ / 4)) * (1 / (D : ℝ)) := by
  intro L P
  let a : ℝ := 1 / 2 - ρ / 4
  let u := Real.log L
  let E : ℝ := (H : ℝ) ^ (1 / (4 * (b : ℝ)))
  let z := Real.exp (L / (100 * (b : ℝ) * u))
  have hL : 1 ≤ L := by linarith [ht.hL100]
  have hu : 1 ≤ u := by linarith [ht.hll40]
  have hL0 : 0 < L := by linarith
  have hu0 : 0 < u := by linarith
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hd0 : (0 : ℝ) < D := by exact_mod_cast hd
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by have := ht.hH4; omega)
  have hc := lastConst_pos b K
  let T := (avoidWindow H x Δ P).filter (fun m => D * m < H ∧ (H - D * m).Prime)
  by_cases hn : T.Nonempty
  case neg =>
    change (T.card : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    have : 0 < Real.log L := hu0
    positivity
  obtain ⟨m,hm⟩ := hn
  rcases mem_filter.mp hm with ⟨hm,hmH,_⟩
  have hw := mem_window.mp (mem_filter.mp hm).1
  have hdH : D ≤ H := (Nat.le_mul_of_pos_right D hw.1.1).trans hmH.le
  have hD : (D : ℝ) * x ≤ H :=
    (mul_le_mul_of_nonneg_left hw.2.1 hd0.le).trans (by exact_mod_cast hmH.le)
  have hz : (⌊z⌋₊ : ℝ) ≤ E := by
    refine (Nat.floor_le (Real.exp_pos _).le).trans ?_
    unfold E
    rw [Real.rpow_def_of_pos hH0, mul_one_div]
    apply Real.exp_le_exp.mpr
    refine div_le_div_of_nonneg_left hL0.le (by positivity) ?_
    nlinarith
  let R := (H : ℝ) * u ^ 2 / (L * L ^ a) * (1 / (D : ℝ))
  have hR : E ≤ R := by
    have hlp : L ^ a ≤ L :=
      Real.rpow_le_self_of_one_le hL (by unfold a; linarith)
    have hmul : E * (L * L ^ a) ≤ x := by
      refine le_trans ?_ hsize
      refine mul_le_mul_of_nonneg_left ?_ (by unfold E; positivity)
      rw [sq]
      exact mul_le_mul_of_nonneg_left hlp hL0.le
    unfold R
    rw [mul_one_div, le_div_iff₀ hd0, le_div_iff₀ (by positivity : 0 < L * L ^ a)]
    calc E * D * (L * L ^ a) = D * (E * (L * L ^ a)) := by ring
      _ ≤ (D : ℝ) * x := mul_le_mul_of_nonneg_left hmul hd0.le
      _ ≤ H := hD
      _ ≤ (H : ℝ) * u ^ 2 := le_mul_of_one_le_right hH0.le (one_le_pow₀ hu)
  have hwD := wExp_loglog D H hdH ht.hL100 ht.hll40
  have hs := sieveSet_exc_card_bound b K H D hb η ρ hρ0 hρ1 ht S hS hSK hd hdH ha
  dsimp only at hs
  have hcmp := compare_final_window D H x Δ P ⌊z⌋₊ hd
  dsimp only at hcmp
  refine (Nat.cast_le.mpr hcmp).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add hs hz).trans ?_
  let A := 400 * (b : ℝ) * Real.exp (3 * (K : ℝ) + 34) + 6
  have hmain : A * H * (u / (L * L ^ a)) * (wExp D / D) ≤ A * Real.exp 31 * R := by
    have hA : 0 ≤ A := by unfold A; positivity
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hwD hd0.le)
      (by positivity : 0 ≤ A * H * (u / (L * L ^ a)))).trans (le_of_eq ?_)
    unfold R u L
    ring
  refine (add_le_add (add_le_add hmain hR) hR).trans (le_of_eq ?_)
  unfold R A a u lastConst
  ring

def siftedTuples {k : ℕ} (H : ℕ) (Y : Fin k → ℝ) (Δ : ℝ) (P : Finset ℕ) :=
  (choices (fun i => avoidWindow H (Y i) Δ P)).filter
    (fun m => valT m < H ∧ (H - valT m).Prime)

def tupleCost (b K ℓ H : ℕ) (ρ Δ : ℝ) : ℝ :=
  let L := Real.log (H : ℝ)
  let a := 1 / 2 - ρ / 4
  lastConst b K * H * (Real.log L) ^ 2 / (L * L ^ a) *
    (harmConst K * max 1 (Real.log Δ) / L ^ a) ^ ℓ

/- Fix the last ℓ coordinates and put their product into the simultaneous
sieve for the first coordinate. The reciprocal of that product factors exactly
over the remaining windows, giving one window logarithm for each of them. -/
set_option maxHeartbeats 4000000 in
lemma siftedTuples_bound {b K H ℓ : ℕ} {η ρ : ℝ} (hb : 1 ≤ b)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht : ExcThresholds b K η ρ H)
    (S : Finset ℕ) (hS : S ⊆ range (blocks ρ H)) (hSK : S.card < 3 * K)
    (Y : Fin (ℓ + 1) → ℝ) (Δ : ℝ) (hΔ : 2 ≤ Δ) (hY : ∀ i, 1 ≤ Y i)
    (hsize : ∀ i, (H : ℝ) ^ (1 / (4 * (b : ℝ))) * (Real.log H) ^ 2 ≤ Y i) :
    ((siftedTuples H Y Δ (prPS ρ H (blocks ρ H) S)).card : ℝ) ≤ tupleCost b K ℓ H ρ Δ := by
  let P := prPS ρ H (blocks ρ H) S
  let B := fun i => avoidWindow H (Y i) Δ P
  let i : Fin (ℓ+1) := 0
  let L := Real.log (H : ℝ)
  let a := 1 / 2 - ρ / 4
  let A := lastConst b K * H * (Real.log L) ^ 2 / (L * L ^ a)
  let G := harmConst K * max 1 (Real.log Δ) / L ^ a
  have hL : 0 < L := by linarith [ht.hL100]
  have hA : 0 ≤ A := by
    have := lastConst_pos b K
    unfold A
    positivity
  have hB : Positive B :=
    fun _ _ hn => (mem_window.mp (mem_filter.mp hn).1).1.1
  have hprod : (∑ r ∈ choices (others B i), (1 : ℝ) / valT r) ≤ G ^ ℓ := by
    rw [sum_choices_inv]
    calc ∏ j, ∑ n ∈ others B i j, (1 : ℝ) / n
        ≤ ∏ _j : Fin ℓ, G := by
          refine prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity) ?_
          intro j _
          exact harm_avoid hb hρ0 hρ1 ht S hS hSK _ Δ (hY (i.succAbove j)) hΔ
            (hsize (i.succAbove j))
      _ = G ^ ℓ := by rw [prod_const, card_univ, Fintype.card_fin]
  unfold siftedTuples
  rw [← sum_boole, sum_choices_at B i]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hprod hA)
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  have ha : Avoid P (valT r) := by
    intro q hq hdiv
    have hqp : q.Prime := by
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hq
      exact (mem_filter.mp hj).2.1
    obtain ⟨j,_,hd⟩ := prime_dvd_finset_prod hqp univ r hdiv
    exact (mem_filter.mp (mem_choices.mp hr j)).2 q hq hd
  have hd := valT_pos (others_pos hB i) hr
  simp only [valT_joinAt, Nat.mul_comm _ (valT r)]
  rw [sum_boole]
  exact last_avoid hb hρ0 hρ1 ht S hS hSK (Y i) Δ (hsize i) (valT r) hd ha

/- The set of all blocks hit by the product is a witness for the union.
Every coordinate avoids primes in the other blocks because it divides the product. -/
set_option maxHeartbeats 4000000 in
lemma exceptional_raw {b K H ℓ : ℕ} {η ρ : ℝ} (hb : 1 ≤ b)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht : ExcThresholds b K η ρ H)
    (Y : Fin (ℓ + 1) → ℝ) (Δ : ℝ) (hΔ : 2 ≤ Δ) (hY : ∀ i, 1 ≤ Y i)
    (hsize : ∀ i, (H : ℝ) ^ (1 / (4 * (b : ℝ))) * (Real.log H) ^ 2 ≤ Y i) :
    |∑ p ∈ (Ioo 1 H).filter (fun p => p.Prime ∧ ¬ typBlock ρ K H (H - p)),
      coeff (windows H Y Δ) (H - p)| ≤ (Real.log H) ^ (ρ / 8) * tupleCost b K ℓ H ρ Δ := by
  let B := blocks ρ H
  let T := (choices (windows H Y Δ)).filter fun m =>
    valT m < H ∧ (H - valT m).Prime ∧ ¬ typBlock ρ K H (valT m)
  let U := (range B).powerset.filter (fun S => S.card < 3 * K)
  let V := fun S => siftedTuples H Y Δ (prPS ρ H B S)
  have hsub : T ⊆ U.biUnion V := by
    intro m hm
    rcases mem_filter.mp hm with ⟨hm,hlt,hpr,hn⟩
    let S := (range B).filter (fun j => hitBlock ρ H j (valT m))
    have hS : S ∈ U := mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),lt_of_not_ge hn⟩
    refine mem_biUnion.mpr ⟨S,hS,mem_filter.mpr ⟨mem_choices.mpr ?_,hlt,hpr⟩⟩
    intro i
    refine mem_filter.mpr ⟨mem_choices.mp hm i,?_⟩
    intro q hq hd
    obtain ⟨j,hj,hqj⟩ := mem_biUnion.mp hq
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    exact hj' (mem_filter.mpr ⟨hj,(hitBlock_iff_mem_prPj ρ H j _).mpr
      ⟨q,hqj,hd.trans (dvd_valT m i)⟩⟩)
  have hc : (U.card : ℝ) ≤ (Real.log H) ^ (ρ / 8) := by
    have hc1 := Nat.cast_le (α := ℝ) |>.mpr (card_subsets_lt B (3 * K))
    push_cast at hc1
    exact hc1.trans ht.hsub_cnt
  have hnn : 0 ≤ tupleCost b K ℓ H ρ Δ := by
    have hL : 0 < Real.log H := by linarith [ht.hL100]
    have := lastConst_pos b K
    have := harmConst_pos K
    unfold tupleCost
    dsimp only
    positivity
  rw [sum_coeff_reflect _ (windows_pos H Y Δ) H (fun n => ¬ typBlock ρ K H n)]
  calc |∑ m ∈ T, signT m|
      ≤ ∑ m ∈ T, |signT m| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ T, (1 : ℝ) := sum_le_sum fun m _ => abs_signT_le_one m
    _ = (T.card : ℝ) := by simp
    _ ≤ ((∑ S ∈ U, (V S).card : ℕ) : ℝ) :=
        Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ S ∈ U, ((V S).card : ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ _S ∈ U, tupleCost b K ℓ H ρ Δ := by
        refine sum_le_sum fun S hS => ?_
        rcases mem_filter.mp hS with ⟨hS,hSK⟩
        exact siftedTuples_bound hb hρ0 hρ1 ht S (mem_powerset.mp hS) hSK Y Δ hΔ hY hsize
    _ = (U.card : ℝ) * tupleCost b K ℓ H ρ Δ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hnn

set_option maxHeartbeats 4000000 in
lemma exceptional_scale {b K H ℓ : ℕ} {ε ρ : ℝ} (hkb : ℓ + 1 ≤ b)
    (hε : 0 < ε) (hρ : 0 < ρ) (hr : ρ * (2 * (b : ℝ) + 4) = ε / 4)
    (ht : ExcThresholds b K (ε / 4) ρ H) (Δ : ℝ) :
    (Real.log H) ^ (ρ / 8) * tupleCost b K ℓ H ρ Δ ≤
      (lastConst b K * harmConst K ^ ℓ) *
        ((H : ℝ) * max 1 (Real.log Δ) ^ ℓ /
          (Real.log H) ^ (1 + ((ℓ+1 : ℕ) : ℝ) / 2 - ε)) := by
  let L := Real.log (H : ℝ)
  let a := 1 / 2 - ρ / 4
  let e := 1 + ((ℓ+1 : ℕ) : ℝ) / 2 - ε
  have hL : 1 ≤ L := by linarith [ht.hL100]
  have hL0 : 0 < L := by linarith
  have hu : 0 ≤ Real.log L := by linarith [ht.hll40]
  have hpow : (Real.log L) ^ 2 ≤ L ^ (ε / 4) := by
    refine (pow_le_pow_left₀ hu ht.hlogL_le 2).trans (le_of_eq ?_)
    rw [← Real.rpow_mul_natCast hL0.le]
    push_cast
    congr 1
    ring
  have hexp : ρ / 8 + ε / 4 + e ≤ 1 + a + a * ℓ := by
    have hb' : (ℓ : ℝ) + 1 ≤ b := by exact_mod_cast hkb
    unfold e a
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hb' hρ.le]
  have hfrac : L ^ (ρ / 8) * (Real.log L) ^ 2 / (L * L ^ a * (L ^ a) ^ ℓ) ≤ 1 / L ^ e := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
      (Real.rpow_nonneg hL0.le _)) (Real.rpow_nonneg hL0.le e)).trans ?_
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
    refine (Real.rpow_le_rpow_of_exponent_le hL hexp).trans (le_of_eq ?_)
    rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one, Real.rpow_mul_natCast hL0.le]
  have hc := lastConst_pos b K
  have hh := harmConst_pos K
  let C := lastConst b K * harmConst K ^ ℓ * ((H : ℝ) * max 1 (Real.log Δ) ^ ℓ)
  have hC : 0 ≤ C := by unfold C; positivity
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hfrac hC).trans (le_of_eq ?_))
  · unfold C tupleCost
    dsimp only
    rw [div_pow, mul_pow]
    unfold L a
    ring
  · unfold C L e
    ring

/- Choose the sieve depth using the shortest allowed coordinate. The two
   logarithms in the error term are then absorbed uniformly in every window. -/
set_option maxHeartbeats 4000000 in
lemma sieve_depth (k : ℕ) (hk : 1 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ b : ℕ, k ≤ b ∧ ∃ H₁ : ℕ, ∀ H ≥ H₁, 4 ≤ H →
      (H : ℝ) ^ (1 / (4 * (b : ℝ))) * (Real.log H) ^ 2 ≤ (H : ℝ) ^ δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / δ)
  let b := max k n
  have hb : k ≤ b := le_max_left _ _
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hk.trans hb
  have hbd : 1 < (b : ℝ) * δ :=
    (div_lt_iff₀ hδ).mp (hn.trans_le (Nat.cast_le.mpr (le_max_right k n)))
  have he : 1 / (4 * (b : ℝ)) + δ / 2 ≤ δ := by
    have h : 1 / (4 * (b : ℝ)) ≤ δ / 2 :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  obtain ⟨H₁,h₁⟩ := Filter.eventually_atTop.1 (eventually_log_power 2 (δ / 2) (by positivity))
  refine ⟨b,hb,H₁,?_⟩
  intro H hH h4
  have h1 : (1 : ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hp := h₁ H hH
  rw [Real.rpow_two] at hp
  have hs : (Real.log H) ^ 2 ≤ (H : ℝ) ^ (δ / 2) := by nlinarith [sq_nonneg (Real.log H)]
  refine (mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (Nat.cast_nonneg H) _)).trans ?_
  rw [← Real.rpow_add (by linarith : (0 : ℝ) < H)]
  exact Real.rpow_le_rpow_of_exponent_le h1 he

/- Use the same block parameter and block count for both estimates.
All constants and lower thresholds are chosen before the height and window data. -/
set_option maxHeartbeats 4000000 in
lemma finish (hGRH : GoldbachQuasiRh.q7f (1 / 2)) (k : ℕ) (hk : 1 ≤ k)
    (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧
      ∀ H : ℕ, H₀ ≤ H → Even H →
        ∀ (Y : Fin k → ℝ) (Δ : ℝ), 2 ≤ Δ → (∀ i, (H : ℝ) ^ δ ≤ Y i) →
          |∑ p ∈ (Ioo 1 H).filter Nat.Prime, coeff (windows H Y Δ) (H - p)| ≤
            C * ((H : ℝ) * max 1 (Real.log Δ) ^ (k - 1) /
              (Real.log (H : ℝ)) ^ (1 + (k : ℝ) / 2 - ε)) := by
  cases k with
  | zero => omega
  | succ ℓ =>
    let k := ℓ + 1
    obtain ⟨b,hkb,H₁,h₁⟩ := sieve_depth k hk δ hδ
    have hb : 1 ≤ b := hk.trans hkb
    let ρ := (ε / 4) / (2 * (b : ℝ) + 4)
    have hρ : 0 < ρ := by unfold ρ; positivity
    have hρ1 : ρ < 1 := by
      unfold ρ
      rw [div_lt_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) b]
    have hr : ρ * (2 * (b : ℝ) + 4) = ε / 4 := div_mul_cancel₀ _ (by positivity)
    obtain ⟨A,hA,hap⟩ := ap_windows hGRH k hk
    obtain ⟨K,hK,D,hD,H₂,_,h₂⟩ :=
      second_bound k hk δ ρ hδ hρ hρ1 1 (13 + (k : ℝ)) (by norm_num) (by positivity)
    obtain ⟨C,hC,H₃,_,h₃⟩ := typical_bound k K hk hK ρ hρ hρ1 A D hA hD
    obtain ⟨H₄,h₄,hth⟩ :=
      eventually_exc_thresholds b K hb hK (ε / 4) (by positivity) (by linarith)
    let C' := lastConst b K * harmConst K ^ ℓ
    have hC' : 0 < C' := mul_pos (lastConst_pos _ _) (pow_pos (harmConst_pos _) _)
    refine ⟨C + C',by positivity,max (max H₁ H₂) (max H₃ H₄),by omega,?_⟩
    intro H hH heven Y Δ hΔ hY
    have ht : ExcThresholds b K (ε / 4) ρ H := hth H (by omega)
    have h4 := ht.hH4
    have hL := (one_lt_log_of_four_le h4).le
    have h1 : (1 : ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
    have htyp := h₃ H (by omega) _ (abs_coeff_le (windows_pos H Y Δ))
      (hap H (by omega) Y Δ) (h₂ H (by omega) heven Y Δ hY)
    have hexc := (exceptional_raw hb hρ hρ1 ht Y Δ hΔ
      (fun i => (Real.one_le_rpow h1 hδ.le).trans (hY i))
      (fun i => (h₁ H (by omega) h4).trans (hY i))).trans
      (exceptional_scale hkb hε hρ hr ht Δ)
    have hscale : (H : ℝ) / (Real.log H) ^ (9 + (k : ℝ)) ≤
        (H : ℝ) * max 1 (Real.log Δ) ^ ℓ / (Real.log H) ^ (1 + (k : ℝ) / 2 - ε) := by
      have hp : 0 < Real.log H := by linarith
      refine (div_le_div_of_nonneg_left (Nat.cast_nonneg H)
        (Real.rpow_pos_of_pos hp (1 + (k : ℝ) / 2 - ε))
        (Real.rpow_le_rpow_of_exponent_le hL (by linarith [Nat.cast_nonneg (α := ℝ) k]))).trans ?_
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _)
        (one_le_pow₀ (le_max_left _ _))) (by positivity)
    rw [← sum_filter_add_sum_filter_not _ (fun p => typBlock ρ K H (H - p)),
      filter_filter, filter_filter, add_mul]
    exact (abs_add_le _ _).trans
      (add_le_add (htyp.trans (mul_le_mul_of_nonneg_left hscale hC.le)) hexc)

end

end ShiftedPrimeWindow
