import Mathlib
import Conjectures.Goldbach.KcDeviationAdditiveStructure
import Conjectures.Goldbach.KcDeviationProgressionSqrtSavingV2.WindowEstimate

open Finset ShortIntervalExceptions
open scoped BigOperators Classical

namespace KcProgSqrtV2

noncomputable section

private def w (p : ℕ) : ℝ := if Nat.Prime p then Real.log (p : ℝ) else 0
private def twin (p : ℕ) : ℝ := if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
private def C2 : ℝ := ∏' p : ℕ, twin p
private def Rfn (n : ℤ) : ℝ := ∑ p ∈ Finset.range (n.toNat + 1), w p * w (n.toNat - p)
private def Sfn (n : ℤ) : ℝ :=
  2 * C2 * ∏ p ∈ (n.toNat).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

private def energy (j : ℕ) (B : Finset ℤ) : ℝ :=
  ∑ f ∈ Fintype.piFinset (fun _ : Fin j => B),
    ∑ g ∈ Fintype.piFinset (fun _ : Fin j => B),
      if (∑ i : Fin j, f i) = (∑ i : Fin j, g i) then (1 : ℝ) else 0

private lemma energy_nonneg (j : ℕ) (B : Finset ℤ) : 0 ≤ energy j B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

private lemma energy_two_le_card_cube (B : Finset ℤ) :
    energy 2 B ≤ (B.card : ℝ) ^ 3 := by
  unfold energy
  have hinner : ∀ f ∈ Fintype.piFinset (fun _ : Fin 2 => B),
      (∑ g ∈ Fintype.piFinset (fun _ : Fin 2 => B),
        if (∑ i : Fin 2, f i) = (∑ i : Fin 2, g i) then (1 : ℝ) else 0) ≤ (B.card : ℝ) := by
    intro f _
    have hsum :
        (∑ g ∈ Fintype.piFinset (fun _ : Fin 2 => B),
          if (∑ i : Fin 2, f i) = (∑ i : Fin 2, g i) then (1 : ℝ) else 0) =
        (((Fintype.piFinset (fun _ : Fin 2 => B)).filter
          (fun g => (∑ i : Fin 2, g i) = ∑ i : Fin 2, f i)).card : ℝ) := by
      rw [Finset.sum_boole]
      congr 2; ext g; simp [eq_comm]
    rw [hsum]
    have hfb := ShortIntervalExceptions.fiber_bound (B := B) 1 (∑ i : Fin 2, f i)
    simpa only [pow_one] using (Nat.cast_le (α := ℝ)).mpr hfb
  calc
    (∑ f ∈ Fintype.piFinset (fun _ : Fin 2 => B),
      ∑ g ∈ Fintype.piFinset (fun _ : Fin 2 => B),
        if (∑ i : Fin 2, f i) = (∑ i : Fin 2, g i) then (1 : ℝ) else 0)
        ≤ ∑ _f ∈ Fintype.piFinset (fun _ : Fin 2 => B), (B.card : ℝ) := Finset.sum_le_sum hinner
    _ = ((Fintype.piFinset (fun _ : Fin 2 => B)).card : ℝ) * (B.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (B.card : ℝ) ^ 3 := by
          rw [Fintype.card_piFinset_const]
          push_cast; ring

private lemma rpow_pow_cancel {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    (x ^ (1 / (n : ℝ))) ^ n = x := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hn', Real.rpow_one]

private lemma rpow_quarter_pow_two {x : ℝ} (hx : 0 ≤ x) {j : ℕ} (hj : 0 < j) :
    (x ^ (1 / (4 * (j : ℝ)))) ^ (2 * j) = Real.sqrt x := by
  have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Real.sqrt_eq_rpow]
  congr 1; push_cast; field_simp [hj']; norm_num

private lemma rpow_one_plus_inv_pow {x : ℝ} (hx : 0 ≤ x) {j : ℕ} (hj : 0 < j) :
    (x ^ (1 + 1 / (2 * (j : ℝ)))) ^ (2 * j) = x ^ (2 * j) * x := by
  have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have hexp : (1 + 1 / (2 * (j : ℝ))) * ((2 * j : ℕ) : ℝ) = ((2 * j + 1 : ℕ) : ℝ) := by
    push_cast; field_simp [hj']
  rw [hexp, Real.rpow_natCast, pow_succ]

private lemma log_3N_ge_one {N : ℝ} (hN : 3 ≤ N) : 1 ≤ Real.log (3 * N) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

/-- Energy lower bound in the exact shape required by `slow_collision_scale`. -/
private lemma energy_lower_of_addStruct {C6 N ϑ0 : ℝ} {m j : ℕ} {B : Finset ℤ}
    (hC6 : 1 ≤ C6) (hN : 3 ≤ N) (hϑ0 : 0 < ϑ0) (hϑ1 : ϑ0 ≤ 1)
    (hm : 2 ≤ m) (hj : 2 ≤ j)
    (hbound : (B.card : ℝ) ≤ 2 * C6 * (1 / ϑ0) * (energy j B) ^ (1 / (2 * (j : ℝ))) *
      (m : ℝ) ^ (1 / (4 * (j : ℝ))) * (Real.log (3 * N)) ^ (1 + 1 / (2 * (j : ℝ)))) :
    let L := ((1 / ϑ0) * Real.log (3 * N)) ^ 2
    let Ceff := (2 * C6) ^ 4
    (B.card : ℝ) ^ (2 * j) / (Real.sqrt (m : ℝ) * L * (Ceff * L ^ 2) ^ j) ≤ energy j B := by
  intro L Ceff
  have hlog1 : 1 ≤ Real.log (3 * N) := log_3N_ge_one hN
  have hinv1 : 1 ≤ 1 / ϑ0 := (one_le_div hϑ0).mpr hϑ1
  have hL1 : 1 ≤ L := by dsimp [L]; nlinarith [one_le_mul_of_one_le_of_one_le hinv1 hlog1]
  have hCeff1 : 1 ≤ Ceff := one_le_pow₀ (by linarith)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hden_pos : 0 < Real.sqrt (m : ℝ) * L * (Ceff * L ^ 2) ^ j := by positivity
  rw [div_le_iff₀ hden_pos]
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg B.card) hbound (2 * j)
  have hj_pos : 0 < j := by omega
  have h2j_pos : 0 < 2 * j := by omega
  have hE_nn : 0 ≤ energy j B := energy_nonneg j B
  have hrhs :
      (2 * C6 * (1 / ϑ0) * (energy j B) ^ (1 / (2 * (j : ℝ))) *
        (m : ℝ) ^ (1 / (4 * (j : ℝ))) * (Real.log (3 * N)) ^ (1 + 1 / (2 * (j : ℝ)))) ^ (2 * j) =
      energy j B * (Real.sqrt (m : ℝ) * Real.log (3 * N) * ((2 * C6) ^ 2 * L) ^ j) := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow]
    have h1 : ((energy j B) ^ (1 / (2 * (j : ℝ)))) ^ (2 * j) = energy j B := by
      have := rpow_pow_cancel hE_nn h2j_pos
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using this
    have h2 : ((m : ℝ) ^ (1 / (4 * (j : ℝ)))) ^ (2 * j) = Real.sqrt (m : ℝ) :=
      rpow_quarter_pow_two hm_pos.le hj_pos
    have h3 : ((Real.log (3 * N)) ^ (1 + 1 / (2 * (j : ℝ)))) ^ (2 * j) =
        (Real.log (3 * N)) ^ (2 * j) * Real.log (3 * N) :=
      rpow_one_plus_inv_pow (by linarith) hj_pos
    rw [h1, h2, h3]
    have hLpow : ((2 * C6) ^ 2 * L) ^ j = (2 * C6) ^ (2 * j) * (1 / ϑ0) ^ (2 * j) * (Real.log (3 * N)) ^ (2 * j) := by
      dsimp [L]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow]; ring
    rw [hLpow]; ring
  rw [hrhs] at hpow
  have hlog_le_L : Real.log (3 * N) ≤ L := by
    dsimp [L]
    have h1 : Real.log (3 * N) ≤ (1 / ϑ0) * Real.log (3 * N) :=
      le_mul_of_one_le_left (by linarith) hinv1
    have h2 : (1 / ϑ0) * Real.log (3 * N) ≤ ((1 / ϑ0) * Real.log (3 * N)) ^ 2 := by
      nlinarith [one_le_mul_of_one_le_of_one_le hinv1 hlog1]
    exact h1.trans h2
  have hbase_le : (2 * C6) ^ 2 * L ≤ Ceff * L ^ 2 := by
    have hC2 : (2 * C6) ^ 2 ≤ Ceff := by
      dsimp [Ceff]; nlinarith [show (2 : ℝ) ≤ 2 * C6 by linarith]
    have hL2 : L ≤ L ^ 2 := by nlinarith
    exact mul_le_mul hC2 hL2 (by positivity) (by positivity)
  have hstep : Real.sqrt (m : ℝ) * Real.log (3 * N) * ((2 * C6) ^ 2 * L) ^ j ≤
      Real.sqrt (m : ℝ) * L * (Ceff * L ^ 2) ^ j := by
    have hjp := pow_le_pow_left₀ (by positivity) hbase_le j
    exact mul_le_mul (mul_le_mul_of_nonneg_left hlog_le_L (Real.sqrt_nonneg _)) hjp (by positivity) (by positivity)
  exact hpow.trans (mul_le_mul_of_nonneg_left hstep hE_nn)

/-- Line-count upper bound along any arithmetic progression, from `j = 2` of `KcDeviationAdditiveStructure`. -/
private lemma line_count_of_addStruct {C6 N ϑ0 : ℝ} {B : Finset ℤ}
    (hC6 : 1 ≤ C6) (hN : 3 ≤ N) (hϑ0 : 0 < ϑ0) (hϑ1 : ϑ0 ≤ 1)
    (hB_all : ∀ z ∈ B, N ≤ (z : ℝ) ∧ (z : ℝ) ≤ 2 * N ∧ Even z ∧ |Rfn z - (z : ℝ) * Sfn z| > ϑ0 * (z : ℝ))
    (hAdd2 : ∀ (y h : ℤ) (q : ℕ), h ≠ 0 → 2 ≤ q →
      (∀ k ∈ Finset.range q, N ≤ ((y + h * (k : ℤ) : ℤ) : ℝ) ∧ ((y + h * (k : ℤ) : ℤ) : ℝ) ≤ 2 * N) →
      ∀ S0 : Finset ℤ, S0.Nonempty → (∀ n ∈ S0, ∃ k ∈ Finset.range q, n = y + h * (k : ℤ)) →
        ((S0.filter (fun n : ℤ => Even n ∧ |Rfn n - (n : ℝ) * Sfn n| > ϑ0 * (n : ℝ))).card : ℝ) ≤
          2 * C6 * (1 / ϑ0) * (energy 2 S0) ^ (1 / (2 * (2 : ℝ))) *
            (q : ℝ) ^ (1 / (4 * (2 : ℝ))) * (Real.log (3 * N)) ^ (1 + 1 / (2 * (2 : ℝ)))) :
    let L := ((1 / ϑ0) * Real.log (3 * N)) ^ 2
    let Ceff := (2 * C6) ^ 4
    ∀ (x h : ℤ) (t : ℕ), h ≠ 0 → 2 ≤ t →
      ((B ∩ ProgressionLine.line x h t).card : ℝ) ≤ Ceff * Real.sqrt (t : ℝ) * L ^ 3 := by
  intro L Ceff x h t hh ht
  have hlog1 : 1 ≤ Real.log (3 * N) := log_3N_ge_one hN
  have hinv1 : 1 ≤ 1 / ϑ0 := (one_le_div hϑ0).mpr hϑ1
  have hL1 : 1 ≤ L := by dsimp [L]; nlinarith [one_le_mul_of_one_le_of_one_le hinv1 hlog1]
  have hCeff1 : 1 ≤ Ceff := one_le_pow₀ (by linarith)
  have hst1 : 1 ≤ Real.sqrt (t : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ t by omega))
  let H := B ∩ ProgressionLine.line x h t
  by_cases hmany : 2 ≤ H.card
  · have hn : H.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y, q, hqt, hsub, hwin⟩ :=
      ShortIntervalExceptions.clip_hits B x h t (fun z hz => ⟨(hB_all z hz).1, (hB_all z hz).2.1⟩) hn
    have hq : 2 ≤ q := by
      have hc := Finset.card_le_card hsub
      rw [ProgressionLine.card_line _ hh] at hc
      exact hmany.trans hc
    have hmem_prog : ∀ n ∈ H, ∃ k ∈ Finset.range q, n = y + h * (k : ℤ) := by
      intro n hn'
      obtain ⟨k, hk, he⟩ := Finset.mem_image.mp (hsub hn')
      exact ⟨k, hk, by simpa only [mul_comm h _] using he.symm⟩
    have hwin' : ∀ k ∈ Finset.range q, N ≤ ((y + h * (k : ℤ) : ℤ) : ℝ) ∧ ((y + h * (k : ℤ) : ℤ) : ℝ) ≤ 2 * N := by
      intro k hk
      simpa only [mul_comm h _] using hwin k hk
    have hraw := hAdd2 y h q hh hq hwin' H hn hmem_prog
    have hfil : H.filter (fun n : ℤ => Even n ∧ |Rfn n - (n : ℝ) * Sfn n| > ϑ0 * (n : ℝ)) = H :=
      Finset.filter_true_of_mem fun z hz => (hB_all z (Finset.mem_inter.mp hz).1).2.2
    rw [hfil] at hraw
    have hpow4 := pow_le_pow_left₀ (Nat.cast_nonneg H.card) hraw 4
    have hE_nn : 0 ≤ energy 2 H := energy_nonneg 2 H
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hrhs4 :
        (2 * C6 * (1 / ϑ0) * (energy 2 H) ^ (1 / (2 * (2 : ℝ))) *
          (q : ℝ) ^ (1 / (4 * (2 : ℝ))) * (Real.log (3 * N)) ^ (1 + 1 / (2 * (2 : ℝ)))) ^ 4 =
        Ceff * (1 / ϑ0) ^ 4 * energy 2 H * Real.sqrt (q : ℝ) * (Real.log (3 * N)) ^ 5 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow]
      have h1 : ((energy 2 H) ^ (1 / (2 * (2 : ℝ)))) ^ 4 = energy 2 H := by
        have := rpow_pow_cancel hE_nn (show 0 < 4 by decide)
        simpa only [Nat.cast_ofNat, show (2 : ℝ) * 2 = 4 by norm_num] using this
      have h2 : ((q : ℝ) ^ (1 / (4 * (2 : ℝ)))) ^ 4 = Real.sqrt (q : ℝ) := by
        have := rpow_quarter_pow_two hq_pos.le (show 0 < 2 by decide)
        simpa only [Nat.cast_ofNat] using this
      have h3 : ((Real.log (3 * N)) ^ (1 + 1 / (2 * (2 : ℝ)))) ^ 4 = (Real.log (3 * N)) ^ 5 := by
        have := rpow_one_plus_inv_pow (show 0 ≤ Real.log (3 * N) by linarith) (show 0 < 2 by decide)
        simpa only [Nat.cast_ofNat, pow_succ] using this
      rw [h1, h2, h3]
    rw [hrhs4] at hpow4
    have hcube := energy_two_le_card_cube H
    have hH_pos : (0 : ℝ) < (H.card : ℝ) := by exact_mod_cast hn.card_pos
    have hH3_pos : (0 : ℝ) < (H.card : ℝ) ^ 3 := pow_pos hH_pos 3
    have hdiv : (H.card : ℝ) ≤ Ceff * (1 / ϑ0) ^ 4 * Real.sqrt (q : ℝ) * (Real.log (3 * N)) ^ 5 := by
      have hstep : (H.card : ℝ) * (H.card : ℝ) ^ 3 ≤
          (Ceff * (1 / ϑ0) ^ 4 * Real.sqrt (q : ℝ) * (Real.log (3 * N)) ^ 5) * (H.card : ℝ) ^ 3 := by
        have h1 : (H.card : ℝ) * (H.card : ℝ) ^ 3 = (H.card : ℝ) ^ 4 := by ring
        rw [h1]
        have h2 : Ceff * (1 / ϑ0) ^ 4 * energy 2 H * Real.sqrt (q : ℝ) * (Real.log (3 * N)) ^ 5 ≤
            Ceff * (1 / ϑ0) ^ 4 * (H.card : ℝ) ^ 3 * Real.sqrt (q : ℝ) * (Real.log (3 * N)) ^ 5 := by
          have hc1 : 0 ≤ Ceff * (1 / ϑ0) ^ 4 := by positivity
          have hc2 : 0 ≤ Real.sqrt (q : ℝ) * (Real.log (3 * N)) ^ 5 := by positivity
          calc Ceff * (1 / ϑ0) ^ 4 * energy 2 H * Real.sqrt (q : ℝ) * (Real.log (3 * N)) ^ 5
              = (Ceff * (1 / ϑ0) ^ 4) * energy 2 H * (Real.sqrt (q : ℝ) * (Real.log (3 * N)) ^ 5) := by ring
            _ ≤ (Ceff * (1 / ϑ0) ^ 4) * (H.card : ℝ) ^ 3 * (Real.sqrt (q : ℝ) * (Real.log (3 * N)) ^ 5) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcube hc1) hc2
            _ = Ceff * (1 / ϑ0) ^ 4 * (H.card : ℝ) ^ 3 * Real.sqrt (q : ℝ) * (Real.log (3 * N)) ^ 5 := by ring
        linarith
      exact le_of_mul_le_mul_right hstep hH3_pos
    have hsq : Real.sqrt (q : ℝ) ≤ Real.sqrt (t : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hqt)
    have hL3 : (1 / ϑ0) ^ 4 * (Real.log (3 * N)) ^ 5 ≤ L ^ 3 := by
      have hL3_eq : L ^ 3 = (1 / ϑ0) ^ 6 * (Real.log (3 * N)) ^ 6 := by dsimp [L]; ring
      rw [hL3_eq]
      have h1 : (1 / ϑ0) ^ 4 ≤ (1 / ϑ0) ^ 6 := pow_le_pow_right₀ hinv1 (by decide)
      have h2 : (Real.log (3 * N)) ^ 5 ≤ (Real.log (3 * N)) ^ 6 := pow_le_pow_right₀ hlog1 (by decide)
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    calc (H.card : ℝ)
        ≤ Ceff * (1 / ϑ0) ^ 4 * Real.sqrt (q : ℝ) * (Real.log (3 * N)) ^ 5 := hdiv
      _ = Ceff * Real.sqrt (q : ℝ) * ((1 / ϑ0) ^ 4 * (Real.log (3 * N)) ^ 5) := by ring
      _ ≤ Ceff * Real.sqrt (t : ℝ) * L ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) hL3 (by positivity) (by positivity)
  · have h1 : (H.card : ℝ) ≤ 1 := by exact_mod_cast (show H.card ≤ 1 by omega)
    exact h1.trans (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hCeff1 hst1) (one_le_pow₀ hL1))

/-- Budget for `log L = 2 * (log (1/ϑ0) + log (log (3N))) ≤ exp (ω * T)` when `T = log lam` is large. -/
private lemma log_L_budget {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ : 0 < δ) :
    let α := max γ (1 / (2 + δ))
    let ω := (α + 1 / 2) / 2
    0 ≤ ω ∧ ω < 1 / 2 ∧
    ∀ᶠ T : ℝ in Filter.atTop, ∀ (N ϑ0 : ℝ), 3 ≤ N →
      (1 + Real.log (Real.log (3 * N))) ^ (2 + δ) ≤ Real.exp T →
      (1 / 2 : ℝ) * Real.exp (-(Real.exp T) ^ γ) ≤ ϑ0 → ϑ0 ≤ 1 →
      Real.log (((1 / ϑ0) * Real.log (3 * N)) ^ 2) ≤ Real.exp (ω * T) := by
  intro α ω
  have hinv_lt : 1 / (2 + δ) < (1 / 2 : ℝ) := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hα_pos : 0 < α := lt_of_lt_of_le hγ0 (le_max_left _ _)
  have hα_lt : α < 1 / 2 := max_lt hγ1 hinv_lt
  have hω_nn : 0 ≤ ω := by dsimp [ω]; linarith
  have hω_lt : ω < 1 / 2 := by dsimp [ω]; linarith
  have hgap : 0 < ω - α := by dsimp [ω]; linarith
  refine ⟨hω_nn, hω_lt, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max 1 (Real.log 6 / (ω - α)))] with T hT N ϑ0 hN hlen hϑlo hϑhi
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hTgap : Real.log 6 ≤ (ω - α) * T := by
    have := (div_le_iff₀ hgap).mp ((le_max_right _ _).trans hT)
    linarith
  have hlam1 : 1 ≤ Real.exp T := Real.one_le_exp (by linarith)
  have hlam_pos : 0 < Real.exp T := Real.exp_pos T
  have hϑ0_pos : 0 < ϑ0 := lt_of_lt_of_le (by positivity) hϑlo
  have hlog1 : 1 ≤ Real.log (3 * N) := log_3N_ge_one hN
  have hinv_le : 1 / ϑ0 ≤ 2 * Real.exp ((Real.exp T) ^ γ) := by
    rw [div_le_iff₀ hϑ0_pos]
    have hmul := mul_le_mul_of_nonneg_left hϑlo (show (0 : ℝ) ≤ 2 * Real.exp ((Real.exp T) ^ γ) by positivity)
    have hcancel : 2 * Real.exp ((Real.exp T) ^ γ) * ((1 / 2 : ℝ) * Real.exp (-(Real.exp T) ^ γ)) = 1 := by
      have : Real.exp ((Real.exp T) ^ γ) * Real.exp (-(Real.exp T) ^ γ) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
    linarith
  have hlog_inv : Real.log (1 / ϑ0) ≤ 1 + (Real.exp T) ^ γ := by
    have h1 := Real.log_le_log (by positivity) hinv_le
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hlog_log : Real.log (Real.log (3 * N)) ≤ (Real.exp T) ^ (1 / (2 + δ)) := by
    have hbase_nn : 0 ≤ 1 + Real.log (Real.log (3 * N)) := by linarith [Real.log_nonneg hlog1]
    have hr := Real.rpow_le_rpow (by positivity) hlen (show (0 : ℝ) ≤ 1 / (2 + δ) by positivity)
    rw [← Real.rpow_mul hbase_nn, mul_one_div_cancel (by linarith : (2 + δ : ℝ) ≠ 0), Real.rpow_one] at hr
    linarith
  have hr1 : (Real.exp T) ^ γ ≤ (Real.exp T) ^ α :=
    Real.rpow_le_rpow_of_exponent_le hlam1 (le_max_left _ _)
  have hr2 : (Real.exp T) ^ (1 / (2 + δ)) ≤ (Real.exp T) ^ α :=
    Real.rpow_le_rpow_of_exponent_le hlam1 (le_max_right _ _)
  have h1_le_r : 1 ≤ (Real.exp T) ^ α := Real.one_le_rpow hlam1 hα_pos.le
  have hlogL : Real.log (((1 / ϑ0) * Real.log (3 * N)) ^ 2) ≤ 6 * (Real.exp T) ^ α := by
    rw [Real.log_pow, Real.log_mul (by positivity) (by linarith)]
    push_cast; linarith
  have hrpow_eq : (Real.exp T) ^ α = Real.exp (α * T) := by
    rw [Real.rpow_def_of_pos hlam_pos, Real.log_exp]; ring_nf
  rw [hrpow_eq] at hlogL
  have h6 : 6 * Real.exp (α * T) ≤ Real.exp (ω * T) := by
    have h6e : (6 : ℝ) ≤ Real.exp ((ω - α) * T) := by
      have := Real.exp_le_exp.mpr hTgap
      rwa [Real.exp_log (by norm_num : (0 : ℝ) < 6)] at this
    calc 6 * Real.exp (α * T)
        ≤ Real.exp ((ω - α) * T) * Real.exp (α * T) :=
          mul_le_mul_of_nonneg_right h6e (Real.exp_pos _).le
      _ = Real.exp (ω * T) := by rw [← Real.exp_add]; congr 1; ring
  exact hlogL.trans h6

/-- Main theorem for `L-goldbach-kc-deviation-progression-sqrt-saving-v2`. -/
theorem prog_sqrt_saving_main :
    ∀ (γ δ : ℝ), 0 < γ → γ < 1 / 2 → 0 < δ →
      ∃ c lam0 : ℝ, 0 < c ∧ 2 ^ 10 ≤ lam0 ∧
      ∀ (N : ℝ) (a d : ℤ) (m : ℕ), 3 ≤ N → d ≠ 0 →
        (∀ k : ℕ, k ∈ Finset.range m →
          N ≤ ((a + d * (k : ℤ) : ℤ) : ℝ) ∧ ((a + d * (k : ℤ) : ℤ) : ℝ) ≤ 2 * N) →
        Real.log (m : ℝ) ≥ max lam0 ((1 + Real.log (Real.log (3 * N))) ^ (2 + δ)) →
        ∀ ϑ : ℝ, (1 / 2 : ℝ) * Real.exp (-(Real.log (m : ℝ)) ^ γ) ≤ ϑ →
          (((Finset.range m).filter (fun k : ℕ =>
            let n := a + d * (k : ℤ);
            Even n ∧ |Rfn n - (n : ℝ) * Sfn n| > ϑ * (n : ℝ))).card : ℝ) <
            Real.sqrt (m : ℝ) * Real.exp (-c * Real.sqrt (Real.log (m : ℝ) * Real.log (Real.log (m : ℝ)))) := by
  obtain ⟨C6, hC6, hAdd⟩ := Conjectures.Goldbach.KcDeviationAdditiveStructure
  let Ceff : ℝ := (2 * C6) ^ 4
  have hCeff : 1 ≤ Ceff := one_le_pow₀ (by linarith)
  intro γ δ hγ0 hγ1 hδ
  obtain ⟨hω_nn, hω_lt, hLbud⟩ := log_L_budget hγ0 hγ1 hδ
  let α : ℝ := max γ (1 / (2 + δ))
  let ω : ℝ := (α + 1 / 2) / 2
  let κ : ℝ := (1 / 2 - ω) / 2
  have hκ : 0 < κ := by dsimp [κ, ω]; linarith
  obtain ⟨η, hη, hsave⟩ := ShortIntervalExceptions.choose_saving hκ hω_lt hCeff
  obtain ⟨κ', _, hκeq, hdep⟩ := ShortIntervalExceptions.choose_depth_fixed hCeff hη hω_nn hω_lt
  have hκ_id : κ' = κ := hκeq
  subst hκ_id
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.mp ((hsave.and hdep).and hLbud)
  refine ⟨η, max ((2 : ℝ) ^ 10) (Real.exp (max 1 T0)), hη, le_max_left _ _, ?_⟩
  intro N a d m hN hd hwin hfloor ϑ hϑ
  let lam : ℝ := Real.log (m : ℝ)
  let T : ℝ := Real.log lam
  let ϑ0 : ℝ := min ϑ 1
  let L : ℝ := ((1 / ϑ0) * Real.log (3 * N)) ^ 2
  let A : ℝ := η * Real.exp (T / 2) * Real.sqrt T
  let v : ℝ := (4 * η / κ) * (Real.exp (T / 2) / Real.sqrt T)
  have hlam : (2 : ℝ) ^ 10 ≤ lam := (le_max_left _ _).trans ((le_max_left _ _).trans hfloor)
  have hlp : 0 < lam := by linarith
  have hTmax : max 1 T0 ≤ T := (Real.le_log_iff_exp_le hlp).mpr
    ((le_max_right _ _).trans ((le_max_left _ _).trans hfloor))
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hTmax
  have heT : Real.exp T = lam := Real.exp_log hlp
  obtain ⟨⟨hsaveT, hdepT⟩, hbudT⟩ := hT0 T ((le_max_right _ _).trans hTmax)
  have hϑ0_lo : (1 / 2 : ℝ) * Real.exp (-lam ^ γ) ≤ ϑ0 := by
    refine le_min hϑ ?_
    have h1 : Real.exp (-lam ^ γ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Real.rpow_nonneg hlp.le γ])
    linarith
  have hϑ0_hi : ϑ0 ≤ 1 := min_le_right _ _
  have hϑ0_pos : 0 < ϑ0 := lt_of_lt_of_le (by positivity) hϑ0_lo
  have hlog1 : 1 ≤ Real.log (3 * N) := log_3N_ge_one hN
  have hinv1 : 1 ≤ 1 / ϑ0 := (one_le_div hϑ0_pos).mpr hϑ0_hi
  have hL1 : 1 ≤ L := by dsimp [L]; nlinarith [one_le_mul_of_one_le_of_one_le hinv1 hlog1]
  have hlen : (1 + Real.log (Real.log (3 * N))) ^ (2 + δ) ≤ Real.exp T := by
    rw [heT]; exact (le_max_right _ _).trans hfloor
  have hlogL_le : Real.log L ≤ Real.exp (ω * T) := hbudT N ϑ0 hN hlen (by rwa [heT]) hϑ0_hi
  have hnum := hsaveT L hL1 hlogL_le
  obtain ⟨hJ, hcost, hspan⟩ := hdepT L hL1 hlogL_le
  have hm : 2 ≤ m := by
    change (2 : ℝ) ^ 10 ≤ Real.log (m : ℝ) at hlam
    by_contra! hm
    have h : m = 0 ∨ m = 1 := by omega
    rcases h with rfl | rfl <;> norm_num at hlam
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hroot : Real.sqrt (lam * T) = Real.exp (T / 2) * Real.sqrt T := by
    rw [Real.sqrt_mul hlp.le, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hlp]
    congr 2; dsimp [T]; ring
  let E := (Finset.range m).filter (fun k : ℕ =>
    let n := a + d * (k : ℤ); Even n ∧ |Rfn n - (n : ℝ) * Sfn n| > ϑ * (n : ℝ))
  let E0 := (Finset.range m).filter (fun k : ℕ =>
    let n := a + d * (k : ℤ); Even n ∧ |Rfn n - (n : ℝ) * Sfn n| > ϑ0 * (n : ℝ))
  have hE_sub_E0 : E ⊆ E0 := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkr, hev, hgt⟩
    refine Finset.mem_filter.mpr ⟨hkr, hev, ?_⟩
    have hn_pos : (0 : ℝ) < ((a + d * (k : ℤ) : ℤ) : ℝ) := by linarith [(hwin k hkr).1]
    have hle : ϑ0 * ((a + d * (k : ℤ) : ℤ) : ℝ) ≤ ϑ * ((a + d * (k : ℤ) : ℤ) : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le
    linarith
  let B := E0.image (fun k : ℕ => a + d * (k : ℤ))
  have hinj : Function.Injective (fun k : ℕ => a + d * (k : ℤ)) := fun i j hij => by
    have : d * (i : ℤ) = d * (j : ℤ) := add_left_cancel hij
    exact_mod_cast mul_left_cancel₀ hd this
  have hcardB : B.card = E0.card := Finset.card_image_of_injective _ hinj
  suffices hE0_lt : (E0.card : ℝ) < Real.sqrt (m : ℝ) * Real.exp (-η * Real.sqrt (lam * T)) by
    exact ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hE_sub_E0)).trans_lt hE0_lt
  rw [← hcardB, hroot, show -η * (Real.exp (T / 2) * Real.sqrt T) = -A by dsimp [A]; ring]
  by_contra! hlarge
  have hbpos : 0 < (B.card : ℝ) := (mul_pos (Real.sqrt_pos.mpr hmpos) (Real.exp_pos _)).trans_le hlarge
  have hB : B.Nonempty := Finset.card_pos.mp (by exact_mod_cast hbpos)
  have hB_mem : ∀ z ∈ B, ∃ k ∈ Finset.range m, z = a + d * (k : ℤ) ∧ Even z ∧
      |Rfn z - (z : ℝ) * Sfn z| > ϑ0 * (z : ℝ) := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨k, (Finset.mem_filter.mp hk).1, rfl, (Finset.mem_filter.mp hk).2⟩
  have hB_all : ∀ z ∈ B, N ≤ (z : ℝ) ∧ (z : ℝ) ≤ 2 * N ∧ Even z ∧
      |Rfn z - (z : ℝ) * Sfn z| > ϑ0 * (z : ℝ) := by
    intro z hz
    obtain ⟨k, hk, rfl, hev, hgt⟩ := hB_mem z hz
    exact ⟨(hwin k hk).1, (hwin k hk).2, hev, hgt⟩
  have hB_fil : B.filter (fun n : ℤ => Even n ∧ |Rfn n - (n : ℝ) * Sfn n| > ϑ0 * (n : ℝ)) = B :=
    Finset.filter_true_of_mem fun z hz => (hB_all z hz).2.2
  have hmom : ∀ j : ℕ, 2 ≤ j →
      (B.card : ℝ) ^ (2 * j) / (Real.sqrt (m : ℝ) * L * (Ceff * L ^ 2) ^ j) ≤ energy j B := by
    intro j hj
    have h2 := (hAdd N ϑ0 hN hϑ0_pos hϑ0_hi a d m hd hm hwin B hB
      (fun z hz => let ⟨k, hk, heq, _⟩ := hB_mem z hz; ⟨k, hk, heq⟩)).2 j hj
    change ((B.filter (fun n : ℤ => Even n ∧ |Rfn n - (n : ℝ) * Sfn n| > ϑ0 * (n : ℝ))).card : ℝ) ≤
        2 * C6 * (1 / ϑ0) * (energy j B) ^ (1 / (2 * (j : ℝ))) *
          (m : ℝ) ^ (1 / (4 * (j : ℝ))) * (Real.log (3 * N)) ^ (1 + 1 / (2 * (j : ℝ))) at h2
    rw [hB_fil] at h2
    exact energy_lower_of_addStruct hC6 hN hϑ0_pos hϑ0_hi hm hj h2
  let J : ℕ := ⌊κ * T⌋₊
  have h2J_ge2 : 2 ≤ 2 ^ J := by
    have : 2 ^ 1 ≤ 2 ^ J := Nat.pow_le_pow_right (by decide) hJ
    simpa using this
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hCpos : 0 < Ceff := lt_of_lt_of_le zero_lt_one hCeff
  have hbud := ShortIntervalExceptions.endpoint_budget hmpos hLpos hCpos hlarge hcost hspan
  obtain ⟨i, hi, hslow⟩ := ShortIntervalExceptions.slow_collision_scale hB hJ hmpos hLpos hCpos
    (Real.exp_pos _) (hmom (2 ^ J) h2J_ge2) hbud
  have h2i_pos : 0 < 2 ^ i := Nat.one_le_pow i 2 (by decide)
  have hu : (B.card : ℝ) * ShortIntervalExceptions.collision B (2 ^ i) ≤ 1 :=
    ShortIntervalExceptions.mass_upper hB h2i_pos
  have hβ : Real.exp (-2 * A) ≤ (B.card : ℝ) * ShortIntervalExceptions.collision B (2 ^ i) := by
    by_cases hi0 : i = 0
    · subst hi0
      rw [pow_zero, ShortIntervalExceptions.collision_one B hB, mul_one_div_cancel hbpos.ne']
      exact Real.exp_le_one_iff.mpr (by
        have hA : 0 ≤ A := by dsimp [A]; positivity
        linarith only [hA])
    · have h2i_ge2 : 2 ≤ 2 ^ i := by
        have : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) this
      let j : ℕ := 2 ^ i
      let D : ℝ := Real.sqrt (m : ℝ) * L * (Ceff * L ^ 2) ^ j
      have hD : 0 < D := by dsimp [D]; positivity
      have hp : 1 / D ≤ ShortIntervalExceptions.collision B j := by
        rw [ShortIntervalExceptions.collision, le_div_iff₀ (pow_pos hbpos _)]
        simpa [D, energy, div_eq_mul_inv, mul_comm] using hmom j h2i_ge2
      refine ShortIntervalExceptions.mass_lower hbpos.le hD hlarge ?_ hp
      have hjmax : (j : ℝ) ≤ ((2 ^ J : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hi.le
      have hcl : 0 ≤ Real.log Ceff + 2 * Real.log L := by
        linarith [Real.log_nonneg hCeff, Real.log_nonneg hL1]
      have hlog_le : Real.log (L * (Ceff * L ^ 2) ^ j) ≤ A := by
        rw [Real.log_mul hLpos.ne' (by positivity), Real.log_pow (Ceff * L ^ 2) j,
          Real.log_mul hCpos.ne' (by positivity), Real.log_pow L 2]
        push_cast
        linarith [mul_le_mul_of_nonneg_right hjmax hcl, hcost]
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (by positivity)] at hexp
      change Real.sqrt (m : ℝ) * L * (Ceff * L ^ 2) ^ j ≤ Real.sqrt (m : ℝ) * Real.exp A
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _)
  have hheavy : ShortIntervalExceptions.TupleLaw.Heavy B (2 ^ i) (Real.exp v) := by
    have hv_eq : (4 * η / κ) * Real.exp (T / 2) / Real.sqrt T = v := by dsimp [v]; ring
    rw [hv_eq] at hslow
    exact ShortIntervalExceptions.TupleLaw.heavy_of_slow B hB (2 ^ i)
      (Real.one_le_exp (by dsimp [v]; positivity))
      (by simpa only [pow_succ, Nat.mul_two] using hslow)
  have hlines := line_count_of_addStruct hC6 hN hϑ0_pos hϑ0_hi hB_all
    (fun y h q hh hq hwin' S0 hS0 hmem => by
      exact (hAdd N ϑ0 hN hϑ0_pos hϑ0_hi y h q hh hq hwin' S0 hS0 hmem).2 2 (by decide))
  have hidx : 2 ^ i = 2 ^ i - 1 + 1 := by omega
  have hβ' : Real.exp (-2 * A) ≤ (B.card : ℝ) * ShortIntervalExceptions.collision B (2 ^ i - 1 + 1) := by
    rwa [← hidx]
  have hu' : (B.card : ℝ) * ShortIntervalExceptions.collision B (2 ^ i - 1 + 1) ≤ 1 := by
    rwa [← hidx]
  have hheavy' : ShortIntervalExceptions.TupleLaw.Heavy B (2 ^ i - 1 + 1) (Real.exp v) := by
    rwa [← hidx]
  have hres := ShortIntervalExceptions.plateau_log_bound B hB (2 ^ i - 1)
    (Real.one_le_exp (by dsimp [v]; positivity)) (by dsimp [A]; positivity)
    hCeff hL1 hβ' hu' hheavy' hlines
  simp only [Real.log_exp] at hres
  have hlow := Real.log_le_log (mul_pos (Real.sqrt_pos.mpr hmpos) (Real.exp_pos _)) hlarge
  rw [Real.log_mul (Real.sqrt_pos.mpr hmpos).ne' (Real.exp_pos _).ne',
    Real.log_sqrt hmpos.le, Real.log_exp] at hlow
  change logCost v + rankCost v * (2 * Real.log Ceff + 6 * Real.log L + 4 * A + 2 * logCost v) <
    Real.exp T / 2 - A at hnum
  rw [heT] at hnum
  exact (not_lt_of_ge hlow) (hres.trans_lt hnum)

end
end KcProgSqrtV2
