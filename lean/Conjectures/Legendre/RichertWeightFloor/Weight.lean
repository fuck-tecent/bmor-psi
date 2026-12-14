import Mathlib

section CorePart

open Finset Filter

namespace LegendreFloor

noncomputable section

def window (n : ℕ) : Finset ℕ := Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n)

def roughWindow (n : ℕ) : Finset ℕ :=
  (window n).filter (fun m => n ≤ m.minFac ^ 4)

def primeBand (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter (fun q => q.Prime ∧ n ≤ q ^ 4)

def count (n d : ℕ) : ℝ :=
  ((roughWindow n).filter (fun m => d ∣ m)).card

def mark (n q : ℕ) : ℝ :=
  1 - Real.log q / Real.log n

def X (n : ℕ) : ℝ := (n : ℝ) ^ 2

def L (n : ℕ) : ℝ := Real.log (X n)

def weight (n : ℕ) : ℝ :=
  let y := Real.sqrt ((n ^ 2 + 2 * n : ℕ) : ℝ)
  ∑ m ∈ roughWindow n,
    (1 - ∑ q ∈ (Nat.primeFactors m).filter (fun (q : ℕ) => (q : ℝ) < y),
      (Nat.factorization m q : ℝ) * (1 - Real.log q / Real.log y))

end

end LegendreFloor

end CorePart

section PowerTailPart

open Filter Finset
open scoped Topology

namespace LegendreFloor

noncomputable section

private def squareHits (n q : ℕ) : Finset ℕ :=
  (roughWindow n).filter (fun m => q ^ 2 ∣ m)

private theorem square_hits_le {n q : ℕ} (hq : 0 < q) :
    ((squareHits n q).card : ℝ) ≤ (2 * (n : ℝ)) / (q : ℝ) ^ 2 + 1 := by
  let d := q ^ 2
  let a := n ^ 2 / d
  let b := (n ^ 2 + 2 * n) / d
  have hd : 0 < d := pow_pos hq _
  have hab : a ≤ b := Nat.div_le_div_right (by omega)
  have hcard : (squareHits n q).card ≤ b - a := by
    rw [← Nat.card_Ioc]
    apply Finset.card_le_card_of_injOn (fun m => m / d)
    · intro m hm
      have hm' : m ∈ squareHits n q := hm
      obtain ⟨hrough, hdiv⟩ := Finset.mem_filter.mp hm'
      have hi := Finset.mem_Ioc.mp ((Finset.mem_filter.mp hrough).1 : m ∈ window n)
      have he : m / d * d = m := Nat.div_mul_cancel hdiv
      apply Finset.mem_Ioc.mpr
      refine ⟨?_, Nat.div_le_div_right hi.2⟩
      by_contra! h
      have hle := (Nat.mul_le_mul_right d h).trans (Nat.div_mul_le_self (n ^ 2) d)
      omega
    · intro x hx y hy he
      have hx' : x ∈ squareHits n q := hx
      have hy' : y ∈ squareHits n q := hy
      have hxdiv := Nat.div_mul_cancel (Finset.mem_filter.mp hx').2
      have hydiv := Nat.div_mul_cancel (Finset.mem_filter.mp hy').2
      exact hxdiv.symm.trans (hydiv ▸ congrArg (fun v : ℕ => v * d) he)
  have hbound : (b - a) * d ≤ 2 * n + d := by
    have hb := Nat.div_mul_le_self (n ^ 2 + 2 * n) d
    have ha := Nat.div_add_mod (n ^ 2) d
    have hr := Nat.mod_lt (n ^ 2) hd
    change b * d ≤ n ^ 2 + 2 * n at hb
    change d * a + n ^ 2 % d = n ^ 2 at ha
    rw [mul_comm d a] at ha
    rw [Nat.sub_mul]
    omega
  have hreal : ((b - a : ℕ) : ℝ) * (q : ℝ)^2 ≤ 2 * (n : ℝ) + (q : ℝ)^2 := by
    simpa [d] using (show (((b - a) * d : ℕ) : ℝ) ≤ ((2*n+d : ℕ) : ℝ) by
      exact_mod_cast hbound)
  calc
    ((squareHits n q).card : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * (n : ℝ) / (q : ℝ)^2 + 1 := by
      have hpos : (0 : ℝ) < (q : ℝ)^2 := pow_pos (by exact_mod_cast hq) _
      apply (le_div_iff₀ hpos).2 at hreal
      rw [add_div, div_self hpos.ne'] at hreal
      exact hreal

private theorem sum_inv_sq_le {r R : ℕ} (hr : 2 ≤ r) (hR : r ≤ R) :
    (∑ q ∈ Ico r R, (1 : ℝ) / (q : ℝ)^2) ≤ 1 / ((r : ℝ) - 1) := by
  let f : ℕ → ℝ := fun q => 1 / ((q : ℝ) - 1)
  calc
    _ ≤ ∑ q ∈ Ico r R, (f q - f (q + 1)) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr.trans (Finset.mem_Ico.mp hq).1
      have hq1 : 0 < (q : ℝ) - 1 := by linarith
      have hq0 : 0 < (q : ℝ) := by linarith
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      have id : (1 : ℝ) / ((q : ℝ) - 1) - 1 / (q : ℝ) =
          1 / (((q : ℝ) - 1) * (q : ℝ)) := by
        field_simp; ring
      rw [id]
      exact one_div_le_one_div_of_le (mul_pos hq1 hq0) (by nlinarith)
    _ = f r - f R := by
      rw [Finset.sum_Ico_eq_sub _ hR, Finset.sum_range_sub', Finset.sum_range_sub']
      ring
    _ ≤ 1 / ((r : ℝ) - 1) := by
      have hh : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr.trans hR
      exact sub_le_self _ (show 0 ≤ f R from one_div_nonneg.mpr (by linarith))

private theorem window_square_gap {n t p q : ℕ}
    (hp : p ≤ n) (hpq : p < q) (hl : n ^ 2 < t * p ^ 2) :
    n ^ 2 + 2 * n < t * q ^ 2 := by
  have htp : n < t * p := by
    by_contra! h
    have hh := Nat.mul_le_mul h hp
    rw [show t * p * p = t * p ^ 2 by ring] at hh
    rw [← pow_two] at hh
    exact (not_le_of_gt hl) hh
  have hsq : t * (p + 1) ^ 2 ≤ t * q ^ 2 :=
    Nat.mul_le_mul_left t (Nat.pow_le_pow_left (by omega) _)
  have hf : t * (p + 1) ^ 2 = t * p ^ 2 + 2 * (t * p) + t := by ring
  omega

private theorem square_hits_large {n R : ℕ} (hn : 0 < n) (hnR : n < R ^ 4) :
    (∑ q ∈ (primeBand n).filter (fun q => R^3 < q), (squareHits n q).card) ≤ 3 * R^2 := by
  rw [← Finset.card_sigma]
  let s := (primeBand n).filter (fun q => R^3 < q)
  have props {p : Σ _ : ℕ, ℕ} (hp : p ∈ s.sigma (squareHits n)) :
      p.1 ≤ n ∧ 0 < p.1 ∧ R ^ 3 < p.1 ∧
      n ^ 2 < p.2 ∧ p.2 ≤ n ^ 2 + 2 * n ∧ p.2 / p.1 ^ 2 * p.1 ^ 2 = p.2 := by
    have hs := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1
    have hq := Finset.mem_Icc.mp (Finset.mem_filter.mp hs.1).1
    have hm := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2
    have hw := Finset.mem_Ioc.mp ((Finset.mem_filter.mp hm.1).1 : p.2 ∈ window n)
    exact ⟨hq.2, by omega, hs.2, hw.1, hw.2, Nat.div_mul_cancel hm.2⟩
  have hs : (s.sigma (squareHits n)).card ≤ (Icc 1 (3 * R^2)).card := by
    apply Finset.card_le_card_of_injOn (fun p : Σ _ : ℕ, ℕ => p.2 / p.1 ^ 2)
    · intro p hp
      obtain ⟨_, _, hRq, hmlo, hmhi, he⟩ := props hp
      apply Finset.mem_Icc.mpr
      refine ⟨?_, ?_⟩
      · by_contra hz
        have hzero : p.2 / p.1 ^ 2 = 0 := Nat.eq_zero_of_not_pos hz
        simp only [hzero, zero_mul] at he
        omega
      · apply Nat.div_le_of_le_mul
        have hn2 : n ^ 2 ≤ R ^ 8 := by
          rw [show R ^ 8 = (R ^ 4) ^ 2 by ring]
          exact Nat.pow_le_pow_left hnR.le _
        have hRq2 : R ^ 6 ≤ p.1 ^ 2 := by
          rw [show R ^ 6 = (R ^ 3) ^ 2 by ring]
          exact Nat.pow_le_pow_left hRq.le _
        have hb : n ^ 2 + 2 * n ≤ 3 * n ^ 2 := by nlinarith
        calc
          p.2 ≤ 3 * n ^ 2 := hmhi.trans hb
          _ ≤ 3 * R ^ 8 := Nat.mul_le_mul_left _ hn2
          _ = 3 * R ^ 2 * R ^ 6 := by ring
          _ ≤ 3 * R ^ 2 * p.1 ^ 2 := Nat.mul_le_mul_left _ hRq2
          _ = _ := mul_comm _ _
    · intro p hp q hq he
      change p.2 / p.1 ^ 2 = q.2 / q.1 ^ 2 at he
      obtain ⟨hpN, _, _, hpLo, hpHi, hpEq⟩ := props hp
      obtain ⟨hqN, _, _, hqLo, hqHi, hqEq⟩ := props hq
      have hpq : p.1 = q.1 := by
        rcases lt_trichotomy p.1 q.1 with h | h | h
        · have hu := window_square_gap hpN h (hpEq ▸ hpLo)
          rw [he, hqEq] at hu
          omega
        · exact h
        · have hu := window_square_gap hqN h (hqEq ▸ hqLo)
          rw [← he, hpEq] at hu
          omega
      exact Sigma.ext hpq (heq_of_eq (by
        calc
          p.2 = p.2 / p.1 ^ 2 * p.1 ^ 2 := hpEq.symm
          _ = q.2 / q.1 ^ 2 * q.1 ^ 2 := congrArg₂ (· * ·) he (congrArg (· ^ 2) hpq)
          _ = q.2 := hqEq))
  simpa [s, Nat.card_Icc] using hs

private theorem square_hits_small {n r : ℕ} (hr : 2 ≤ r) (hrn : r ^ 4 ≤ n) :
    (∑ q ∈ (primeBand n).filter (fun q => q ≤ (r + 1)^3),
      ((squareHits n q).card : ℝ)) ≤
        2 * (n : ℝ) / ((r : ℝ) - 1) + ((r : ℝ) + 1)^3 + 1 := by
  let R := (r + 1) ^ 3 + 1
  let s := (primeBand n).filter (fun q => q ≤ (r + 1)^3)
  have hR : r ≤ R := by
    have h := Nat.pow_le_pow_right (by omega : 0 < r+1) (by decide : 1 ≤ 3)
    simp only [pow_one] at h
    dsimp [R]
    omega
  have hsubset : s ⊆ Ico r R := by
    intro q hq
    have h := Finset.mem_filter.mp hq
    have hnq := (Finset.mem_filter.mp h.1).2.2
    refine Finset.mem_Ico.mpr ⟨?_, Nat.lt_succ_of_le h.2⟩
    by_contra! hqr
    exact (not_lt_of_ge (hrn.trans hnq)) (Nat.pow_lt_pow_left hqr (by decide : 4 ≠ 0))
  calc
    _ ≤ ∑ q ∈ s, (2 * (n : ℝ) / (q : ℝ)^2 + 1) := by
      refine Finset.sum_le_sum fun q hq => square_hits_le ?_
      have h := (Finset.mem_Ico.mp (hsubset hq)).1
      omega
    _ ≤ ∑ q ∈ Ico r R, (2 * (n : ℝ) / (q : ℝ)^2 + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)
    _ = 2 * (n : ℝ) * (∑ q ∈ Ico r R, 1 / (q : ℝ)^2) + ((Ico r R).card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp [div_eq_mul_inv]
    _ ≤ 2 * (n : ℝ) / ((r : ℝ) - 1) + ((r : ℝ) + 1)^3 + 1 := by
      have hm := mul_le_mul_of_nonneg_left (sum_inv_sq_le hr hR) (by positivity : 0 ≤ 2 * (n : ℝ))
      have hc : ((Ico r R).card : ℝ) ≤ ((r : ℝ) + 1)^3 + 1 := by
        rw [Nat.card_Ico]
        simpa [R] using (show ((R - r : ℕ) : ℝ) ≤ (R : ℝ) by
          exact_mod_cast Nat.sub_le R r)
      simpa only [mul_one_div, add_assoc] using add_le_add hm hc

private theorem excess_le {n m q : ℕ} (hn : 3 ≤ n) (hm : m ∈ roughWindow n)
    (hq : q ∈ primeBand n) :
    (m.factorization q : ℝ) - (if q ∣ m then 1 else 0) ≤
      if q ^ 2 ∣ m then 12 else 0 := by
  have hwin := Finset.mem_Ioc.mp ((Finset.mem_filter.mp hm).1 : m ∈ window n)
  obtain ⟨hprime, hnq⟩ := (Finset.mem_filter.mp hq).2
  have hm0 : m ≠ 0 := by omega
  by_cases hsq : q ^ 2 ∣ m
  · have hfac : m.factorization q ≤ 12 := by
      by_contra! h
      have hpow : q ^ 12 ∣ m := (hprime.pow_dvd_iff_le_factorization hm0).2 h.le
      have hmle := Nat.le_of_dvd (by omega : 0 < m) hpow
      have hnle : n ^ 3 ≤ q ^ 12 := by
        rw [show q ^ 12 = (q ^ 4) ^ 3 by ring]
        exact Nat.pow_le_pow_left hnq _
      have hlow : n ^ 2 + 2 * n < n ^ 3 := by
        have hh := Nat.mul_le_mul_left (n^2) hn
        nlinarith
      exact (not_le_of_gt (hlow.trans_le (hnle.trans hmle))) hwin.2
    rw [ite_eq_left hsq]
    have hqdiv : q ∣ m := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hsq
    rw [ite_eq_left hqdiv]
    have hc : (m.factorization q : ℝ) ≤ 12 := by exact_mod_cast hfac
    linarith
  · rw [ite_eq_right hsq]
    by_cases hd : q ∣ m
    · rw [ite_eq_left hd]
      have hfac : m.factorization q ≤ 1 := by
        by_contra! h
        exact hsq ((hprime.pow_dvd_iff_le_factorization hm0).2 h)
      have hc : (m.factorization q : ℝ) ≤ 1 := by exact_mod_cast hfac
      linarith
    · simp [hd, Nat.factorization_eq_zero_of_not_dvd hd]

private theorem powers_bound {n : ℕ} (hn : 16 ≤ n) :
    (∑ m ∈ roughWindow n, ∑ q ∈ primeBand n,
      ((m.factorization q : ℝ) - if q ∣ m then (1 : ℝ) else 0)) ≤
      500 * (n : ℝ) ^ (3 / 4 : ℝ) := by
  let r := Nat.sqrt (Nat.sqrt n)
  have hr : 2 ≤ r := Nat.le_sqrt'.2 (Nat.le_sqrt'.2 (by norm_num; omega))
  have hrn : r ^ 4 ≤ n := by
    have h₁ := Nat.sqrt_le' (Nat.sqrt n)
    have h₂ := Nat.sqrt_le' n
    rw [show r^4 = (r^2)^2 by ring]
    exact (Nat.pow_le_pow_left h₁ 2).trans h₂
  have hnR : n < (r + 1)^4 := by
    have h₁ : Nat.sqrt n < (r+1)^2 := Nat.sqrt_lt'.1 (Nat.lt_succ_self r)
    have h₂ : n < ((r+1)^2)^2 := Nat.sqrt_lt'.1 h₁
    convert h₂ using 1; ring
  have hsum : (∑ q ∈ primeBand n, ((squareHits n q).card : ℝ)) ≤
      2 * (n : ℝ) / ((r : ℝ) - 1) + ((r : ℝ) + 1)^3 + 1 + 3 * ((r : ℝ) + 1)^2 := by
    have hlarge : (∑ q ∈ (primeBand n).filter (fun q => (r+1)^3 < q),
        ((squareHits n q).card : ℝ)) ≤ 3 * ((r : ℝ) + 1)^2 := by
      exact_mod_cast square_hits_large (by omega : 0 < n) hnR
    rw [← Finset.sum_filter_add_sum_filter_not (primeBand n)
      (fun q => q ≤ (r+1)^3) (fun q => ((squareHits n q).card : ℝ))]
    simp only [not_le]
    exact add_le_add (square_hits_small hr hrn) hlarge
  let a : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  have ha0 : 0 ≤ a := Real.rpow_nonneg (by positivity) _
  have ha4 : a^4 = (n : ℝ) := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ))]
    norm_num
  have ha3 : a^3 = (n : ℝ) ^ (3 / 4 : ℝ) := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ))]
    norm_num
  have hr0 : 0 ≤ (r : ℝ) := by positivity
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hral : (r : ℝ) ≤ a := by
    apply (pow_le_pow_iff_left₀ hr0 ha0 (by decide : 4 ≠ 0)).1
    rw [ha4]
    exact_mod_cast hrn
  have hau : a ≤ (r : ℝ)+1 := by
    apply (pow_le_pow_iff_left₀ ha0 (by positivity) (by decide : 4 ≠ 0)).1
    rw [ha4]
    exact_mod_cast hnR.le
  have hp3 : ((r : ℝ)+1)^3 ≤ 8 * a^3 := by
    have h : (r : ℝ)+1 ≤ 2*a := by linarith
    calc
      _ ≤ (2*a)^3 := pow_le_pow_left₀ (by positivity) h _
      _ = _ := by ring
  have hp2 : ((r : ℝ)+1)^2 ≤ ((r : ℝ)+1)^3 := by
    nlinarith [mul_nonneg hr0 (sq_nonneg ((r : ℝ)+1))]
  have hi : (1 : ℝ) ≤ a^3 := by
    simpa only [one_pow] using (pow_le_pow_left₀ zero_le_one (by linarith : 1 ≤ a) 3)
  have hfrac : 2 * (n : ℝ) / ((r : ℝ) - 1) ≤ 6 * a^3 := by
    apply (div_le_iff₀ (by linarith : 0 < (r : ℝ)-1)).2
    rw [← ha4]
    have h := mul_le_mul_of_nonneg_right (show 2*a ≤ 6*((r : ℝ)-1) by linarith)
      (show 0 ≤ a^3 by positivity)
    nlinarith
  calc
    _ ≤ ∑ m ∈ roughWindow n, ∑ q ∈ primeBand n, (if q^2 ∣ m then (12 : ℝ) else 0) :=
      Finset.sum_le_sum fun _ hm => Finset.sum_le_sum fun _ hq => excess_le (by omega) hm hq
    _ = 12 * (∑ q ∈ primeBand n, ((squareHits n q).card : ℝ)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_filter]
      simp [squareHits, mul_comm]
    _ ≤ 500 * (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← ha3]
      nlinarith

theorem powers_negligible (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∑ m ∈ roughWindow n, ∑ q ∈ primeBand n,
      ((Nat.factorization m q : ℝ) - if q ∣ m then (1 : ℝ) else 0)) ≤
        ε * n / Real.log n := by
  have hl := (Asymptotics.isLittleO_iff.mp
    (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 4 : ℝ))))
      (show 0 < ε / 500 by positivity)
  have hl' := tendsto_natCast_atTop_atTop (R := ℝ).eventually hl
  filter_upwards [hl', eventually_ge_atTop (16 : ℕ)] with n hlog hn
  have hnr : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hlogp : 0 < Real.log (n : ℝ) := Real.log_pos hnr
  rw [Real.norm_eq_abs, abs_of_pos hlogp, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hn0 _)] at hlog
  refine (powers_bound hn).trans ((le_div_iff₀ hlogp).2 ?_)
  have h := mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ 500 * (n : ℝ) ^ (3 / 4 : ℝ) by positivity)
  calc
    _ ≤ (500 * (n : ℝ) ^ (3 / 4 : ℝ)) * (ε / 500 * (n : ℝ) ^ (1 / 4 : ℝ)) := h
    _ = ε * ((n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add (by linarith : 0 < (n : ℝ))]; norm_num

end

end LegendreFloor

end PowerTailPart

section WeightPart

open Finset Filter

namespace LegendreFloor

noncomputable section

theorem log_square (n : ℕ) : L n = 2 * Real.log n := by
  simp [L, X, Real.log_pow]

theorem x_scale (n : ℕ) : 2 * (n : ℝ) / L n = (n : ℝ) / Real.log n := by
  rw [log_square]
  exact mul_div_mul_left (n : ℝ) (Real.log n) (by norm_num : (2 : ℝ) ≠ 0)

theorem mark_bounds {n q : ℕ} (hn : 3 ≤ n) (hq : q ∈ primeBand n) :
    0 ≤ mark n q ∧ mark n q ≤ 1 := by
  obtain ⟨hq2,hqn⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
  have hl := Real.log_pos (by exact_mod_cast (show 1 < n by omega) : (1 : ℝ) < n)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hlq := Real.log_nonneg hq1
  have hle := Real.log_le_log (by linarith : (0 : ℝ) < q) (by exact_mod_cast hqn : (q : ℝ) ≤ n)
  unfold mark
  constructor
  · exact sub_nonneg.mpr ((div_le_one hl).mpr hle)
  · exact sub_le_self _ (div_nonneg hlq hl.le)

private theorem root_bounds {n : ℕ} :
    (n : ℝ) ≤ Real.sqrt ((n ^ 2 + 2 * n : ℕ) : ℝ) ∧
    Real.sqrt ((n ^ 2 + 2 * n : ℕ) : ℝ) < (n : ℝ) + 1 := by
  constructor
  · apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    push_cast
    linarith
  · apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
    push_cast
    nlinarith

private theorem root_log_error {n : ℕ} (hn : 3 ≤ n) :
    let y := Real.sqrt ((n ^ 2 + 2 * n : ℕ) : ℝ)
    0 ≤ 1 / Real.log n - 1 / Real.log y ∧
    3 * Real.log n * (1 / Real.log n - 1 / Real.log y) ≤ 3 / n := by
  intro y
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hny : (n : ℝ) ≤ y := root_bounds.1
  have hy : y < (n : ℝ) + 1 := root_bounds.2
  have h1 : 1 ≤ Real.log (n : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ (n : ℝ) by linarith [Real.exp_one_lt_d9])
  have hly := Real.log_le_log hn0 hny
  have he : Real.log y - Real.log n ≤ 1 / n := by
    rw [← Real.log_div (by linarith) hn0.ne']
    have t := Real.log_le_sub_one_of_pos (div_pos (show 0 < y by linarith) hn0)
    refine t.trans ?_
    rw [sub_le_iff_le_add, show 1 / (n : ℝ) + 1 = (1 + n) / n by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  constructor
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) hly)
  · have hn1 : 0 < Real.log n := by linarith
    have hy1 : 0 < Real.log y := by linarith
    calc
      _ = 3 * (Real.log y - Real.log n) / Real.log y := by
        field_simp
      _ ≤ 3 * (Real.log y - Real.log n) :=
        div_le_self (by linarith) (by linarith)
      _ ≤ 3 / n := by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ 3 by norm_num)

theorem product_log_bound {n m : ℕ} (hn : 3 ≤ n) (hm : m ∈ roughWindow n)
    (S : Finset ℕ) (hs : S ⊆ m.primeFactors) :
    (∑ q ∈ S, (m.factorization q : ℝ) * Real.log q) ≤ 3 * Real.log n := by
  have hm' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
  have hb : m ≤ n ^ 3 := by
    have h1 : 2 * n ≤ 2 * n ^ 2 := by nlinarith
    have h2 := Nat.mul_le_mul_left (n ^ 2) hn
    nlinarith
  calc
    _ ≤ ∑ q ∈ m.primeFactors, (m.factorization q : ℝ) * Real.log q := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hs
      intro q hq _
      have hq1 := (Nat.mem_primeFactors.mp hq).1.one_lt.le
      exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hq1))
    _ = Real.log m := by
      have h := Real.log_nat_eq_sum_factorization m
      simpa only [Finsupp.sum, Nat.support_factorization] using h.symm
    _ ≤ Real.log ((n : ℝ) ^ 3) :=
      Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hb)
    _ = 3 * Real.log n := by rw [Real.log_pow]; norm_num

private theorem one_row {n m : ℕ} (hn : 3 ≤ n) (hm : m ∈ roughWindow n) :
    let y := Real.sqrt ((n ^ 2 + 2 * n : ℕ) : ℝ)
    (∑ q ∈ m.primeFactors.filter (fun q : ℕ => (q : ℝ) < y),
      (m.factorization q : ℝ) * (1 - Real.log q / Real.log y)) ≤
    (∑ q ∈ primeBand n,
      ((if q ∣ m then mark n q else 0) +
        ((m.factorization q : ℝ) - if q ∣ m then 1 else 0))) + 3 / n := by
  intro y
  let S := m.primeFactors.filter (fun q : ℕ => (q : ℝ) < y)
  have hsd : S ⊆ m.primeFactors := Finset.filter_subset _ _
  have hs : S ⊆ primeBand n := by
    intro q hq
    obtain ⟨hqp, hqm, _⟩ := Nat.mem_primeFactors.mp (hsd hq)
    have hb := (Finset.mem_filter.mp hq).2
    have hl : (q : ℝ) < n + 1 := hb.trans root_bounds.2
    have hqn : q < n + 1 := by exact_mod_cast hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.two_le, by omega⟩,hqp,
      (Finset.mem_filter.mp hm).2.trans
        (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hqp.two_le hqm) 4)⟩
  let e := 1 / Real.log n - 1 / Real.log y
  have he0 : 0 ≤ e := (root_log_error hn).1
  have hsum : (∑ q ∈ S, (m.factorization q : ℝ) * mark n q) ≤
      ∑ q ∈ primeBand n, (m.factorization q : ℝ) * mark n q := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hs
    exact fun q hq _ => mul_nonneg (by positivity) (mark_bounds hn hq).1
  calc
    _ = (∑ q ∈ S, (m.factorization q : ℝ) * mark n q) +
        (∑ q ∈ S, (m.factorization q : ℝ) * Real.log q) * e := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q _
      dsimp [e, mark]
      ring
    _ ≤ _ := by
      apply add_le_add
      · refine hsum.trans (Finset.sum_le_sum ?_)
        intro q hq
        by_cases h : q ∣ m
        · rw [ite_eq_left h, ite_eq_left h]
          have hp := (Finset.mem_filter.mp hq).2.1
          have hm0 : m ≠ 0 := by
            have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
            omega
          have hfac : 1 ≤ (m.factorization q : ℝ) := by
            exact_mod_cast (Nat.succ_le_of_lt (hp.factorization_pos_of_dvd hm0 h))
          nlinarith [(mark_bounds hn hq).2]
        · rw [ite_eq_right h, ite_eq_right h, Nat.factorization_eq_zero_of_not_dvd h]
          simp
      · exact (mul_le_mul_of_nonneg_right (product_log_bound hn hm S hsd) he0).trans
          (root_log_error hn).2

private theorem six_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (6 : ℝ) ≤ ε * n / Real.log n := by
  have he := (Asymptotics.isLittleO_iff.mp
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)))
      (show (0 : ℝ) < ε/6 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually he,
    eventually_ge_atTop (3 : ℕ)] with n h hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hl := Real.log_pos hn1
  rw [Real.norm_eq_abs, abs_of_pos hl, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ))] at h
  rw [le_div_iff₀ hl]
  linarith

theorem lower_weight (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, count n 1 -
      (∑ q ∈ primeBand n, mark n q * count n q) -
      ε * (n / Real.log n) ≤ weight n := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), powers_negligible (ε/2) (half_pos hε),
    six_eventually (ε/2) (half_pos hε)] with n hn hpow hsix
  let y := Real.sqrt ((n ^ 2 + 2 * n : ℕ) : ℝ)
  have hm := Finset.sum_le_sum (s := roughWindow n) (fun m hm => one_row hn hm)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hm
  have hcard : ((roughWindow n).card : ℝ) ≤ 2 * n := by
    have h : (roughWindow n).card ≤ (window n).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h' : (window n).card = 2 * n := by
      simp only [window, Nat.card_Ioc, Nat.add_sub_cancel_left]
    rw [h'] at h
    exact_mod_cast h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have herr : ((roughWindow n).card : ℝ) * (3 / n) ≤ (ε/2) * n / Real.log n := by
    refine le_trans (mul_le_mul_of_nonneg_right hcard (by positivity)) ?_
    rw [show 2 * (n : ℝ) * (3 / n) = 6 by field_simp; ring]
    exact hsix
  have hpair :
      (∑ m ∈ roughWindow n, ∑ q ∈ primeBand n, if q ∣ m then mark n q else 0) =
        ∑ q ∈ primeBand n, mark n q * count n q := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => by
      rw [← Finset.sum_filter]
      simp [count, mul_comm]
  rw [hpair] at hm
  rw [weight, Finset.sum_sub_distrib]
  have hc : count n 1 = ((roughWindow n).card : ℝ) := by simp [count]
  rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [mul_div_assoc] at hpow herr
  linarith only [hpow, herr, hm]

theorem weight_of_bounds
    (hbase : ∀ᶠ n : ℕ in atTop, 4.478 * (2 * n / L n) ≤ count n 1)
    (hmarks : ∀ᶠ n : ℕ in atTop,
      (∑ q ∈ primeBand n, mark n q * count n q) ≤ (3.144 : ℝ) * (2 * n / L n)) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, (4 / 3 : ℝ) * n / Real.log n ≤ weight n := by
  have h : ∀ᶠ n : ℕ in atTop, (4 / 3 : ℝ) * n / Real.log n ≤ weight n := by
    filter_upwards [hbase, hmarks, lower_weight 0.0005 (by norm_num), eventually_ge_atTop (3 : ℕ)]
      with n hb hu hw hn
    rw [x_scale] at hb hu
    have hl := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast (show 1 < n by omega))
    have hpos : 0 ≤ (n : ℝ) / Real.log n := by positivity
    rw [mul_div_assoc]
    linarith
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  exact ⟨max 3 M, le_max_left _ _, fun n hn => hM n ((le_max_right _ _).trans hn)⟩

end

end LegendreFloor

end WeightPart
