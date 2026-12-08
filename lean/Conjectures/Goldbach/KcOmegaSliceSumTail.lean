import Mathlib

namespace KcSliceTail

private theorem decay_ratio (a b k D : ℝ) (hb : 0 < b) (hk : 0 ≤ k)
    (hab : a ≤ b - k) (hbD : b ≤ D) :
    a / b ≤ Real.exp (-k / D) := by
  have hD : 0 < D := lt_of_lt_of_le hb hbD
  have hfrac : k / D ≤ k / b := by
    exact (div_le_div_iff₀ hD hb).2 (mul_le_mul_of_nonneg_left hbD hk)
  have h₁ : a / b ≤ 1 - k / b := by
    simpa only [sub_div, div_self hb.ne'] using div_le_div_of_nonneg_right hab hb.le
  calc
    a / b ≤ 1 - k / b := h₁
    _ ≤ -k / D + 1 := by rw [neg_div]; linarith
    _ ≤ _ := Real.add_one_le_exp _

private theorem decay_iterate (f : ℕ → ℝ) (D : ℝ) (d : ℕ)
    (h : ∀ k < d, f (k + 1) ≤ f k * Real.exp (-(k : ℝ) / D)) :
    f d ≤ f 0 * Real.exp (-(d : ℝ) * ((d : ℝ) - 1) / (2 * D)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih fun k hk => h k (by omega)
    calc
      f (d + 1) ≤ _ := h d (by omega)
      _ ≤ (f 0 * Real.exp (-(d : ℝ) * ((d : ℝ) - 1) / (2 * D))) *
          Real.exp (-(d : ℝ) / D) :=
        mul_le_mul_of_nonneg_right hprev (Real.exp_pos _).le
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        push_cast
        congr 2
        ring

theorem peak_decay (μ D : ℝ) (r i : ℕ) (hμ : 0 < μ) (hμD : μ ≤ D)
    (hrD : (r : ℝ) ≤ D) (hi : i ≤ r) :
    let s := min r (Nat.floor μ)
    let d := (i - s) + (s - i)
    μ ^ i / (i.factorial : ℝ) ≤ (μ ^ s / (s.factorial : ℝ)) *
      Real.exp (-(d : ℝ) * ((d : ℝ) - 1) / (2 * D)) := by
  let s := min r (Nat.floor μ)
  let t (j : ℕ) := μ ^ j / (j.factorial : ℝ)
  change t i ≤ t s * Real.exp (-(((i - s) + (s - i) : ℕ) : ℝ) *
    ((((i - s) + (s - i) : ℕ) : ℝ) - 1) / (2 * D))
  have ht (j : ℕ) : 0 ≤ t j := by dsimp [t]; positivity
  have hup (j : ℕ) : t (j + 1) = t j * (μ / ((j : ℝ) + 1)) := by
    simp only [t, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [div_mul_eq_div_div]
    ring
  have hdown (j : ℕ) : t j = t (j + 1) * (((j : ℝ) + 1) / μ) := by
    rw [hup]
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hμ.ne', hj]
  by_cases hsi : s < i
  · have hs : s = Nat.floor μ := by dsimp [s] at *; omega
    have hμs : μ < (s : ℝ) + 1 := hs ▸ Nat.lt_floor_add_one μ
    have h := decay_iterate (fun k => t (s + k)) D (i - s) (by
      intro k hk
      change t (s + k + 1) ≤ t (s + k) * _
      rw [hup]
      apply mul_le_mul_of_nonneg_left _ (ht _)
      apply decay_ratio
      · positivity
      · positivity
      · push_cast
        linarith
      · have hj : s + k + 1 ≤ r := by omega
        have hj' : ((s + k + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast hj
        push_cast at hj' ⊢
        linarith)
    have hsum : s + (i - s) = i := by omega
    simpa only [hsum, Nat.sub_eq_zero_of_le hsi.le, Nat.add_zero] using h
  · have hsμ : (s : ℝ) ≤ μ := by
      have hs' : s ≤ Nat.floor μ := min_le_right _ _
      exact (show (s : ℝ) ≤ Nat.floor μ by exact_mod_cast hs').trans (Nat.floor_le hμ.le)
    have h := decay_iterate (fun k => t (s - k)) D (s - i) (by
      intro k hk
      have hks : k ≤ s := by omega
      have hpred : s - (k + 1) + 1 = s - k := by omega
      calc
        t (s - (k + 1)) = t (s - k) * ((((s - k : ℕ) : ℝ)) / μ) := by
          conv_lhs => rw [hdown]
          have hc : ((s - (k + 1) : ℕ) : ℝ) + 1 = (s - k : ℕ) := by exact_mod_cast hpred
          rw [hpred, hc]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (ht _)
          apply decay_ratio _ _ _ _ hμ (by positivity) _ hμD
          rw [Nat.cast_sub hks]
          linarith)
    have hsub : s - (s - i) = i := by omega
    simpa only [hsub, Nat.sub_zero, Nat.sub_eq_zero_of_le (show i ≤ s by omega),
      Nat.zero_add] using h

theorem tail_sum (P C L g : ℝ) (r s : ℕ) (a : ℕ → ℝ) (hP : 3 ≤ P)
    (hC : 1 ≤ C) (hL : 4 ≤ L) (hg : 1 ≤ g) (hr : (r : ℝ) ≤ C * L)
    (hs : s ≤ r) (ha : ∀ i, i ≤ r → 0 ≤ a i)
    (hpeak : ∀ i, i ≤ r → let d := (i - s) + (s - i);
      a i ≤ g * a s * Real.exp (-(d : ℝ) * ((d : ℝ) - 1) / (2 * (P + C) * L)))
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∑ i ∈ (Finset.range (r+1)).filter (fun i => ε * L < (((i - s) + (s - i) : ℕ) : ℝ)), a i)
      ≤ g * (C * L + 1) * Real.exp (-(ε^2 * L) / (4 * (P + C))) *
        ∑ i ∈ Finset.range (r+1), a i := by
  classical
  let R := Finset.range (r + 1)
  let T := R.filter (fun i => ε * L < (((i - s) + (s - i) : ℕ) : ℝ))
  let S := ∑ i ∈ R, a i
  let z := -(ε ^ 2 * L) / (4 * (P + C))
  change ∑ i ∈ T, a i ≤ g * (C * L + 1) * Real.exp z * S
  have hLpos : 0 < L := by linarith
  have hPC : 0 < P + C := by linarith
  have hsub : T ⊆ R := Finset.filter_subset _ _
  have hmem {i : ℕ} (hi : i ∈ R) : i ≤ r := by
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i hi => ha i (hmem hi))
  have hg0 : 0 ≤ g := by linarith
  by_cases hsmall : ε * L < 2
  · have hnum : ε ^ 2 * L ≤ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hε1 (show 0 ≤ ε * L by positivity)
      nlinarith only [hmul, hsmall]
    have hz : -(1 / 2 : ℝ) ≤ z := by
      apply (le_div_iff₀ (show 0 < 4 * (P + C) by positivity)).2
      nlinarith only [hnum, hP, hC]
    have hexp : 1 / 2 ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
    have hCL : 2 ≤ C * L + 1 := by
      nlinarith only [mul_le_mul_of_nonneg_right hC hLpos.le, hL]
    have hcoef : 1 ≤ g * (C * L + 1) * Real.exp z := calc
      1 = (1 : ℝ) * 2 * (1 / 2) := by norm_num
      _ ≤ g * (C * L + 1) * Real.exp z := by gcongr
    calc
      ∑ i ∈ T, a i ≤ S := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun i hi _ => ha i (hmem hi))
      _ = 1 * S := (one_mul S).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hS
  · have has : a s ≤ S := Finset.single_le_sum (fun i hi => ha i (hmem hi))
        (show s ∈ R from Finset.mem_range.mpr (Nat.lt_succ_of_le hs))
    have hpoint (i : ℕ) (hi : i ∈ T) : a i ≤ g * Real.exp z * S := by
      let d : ℝ := (((i - s) + (s - i) : ℕ) : ℝ)
      have hd : ε * L < d := (Finset.mem_filter.mp hi).2
      have h2 : 2 ≤ d := le_trans (le_of_not_gt hsmall) hd.le
      have hsq : (ε * L) ^ 2 ≤ d ^ 2 :=
        pow_le_pow_left₀ (by positivity) hd.le 2
      have hdprod : (ε * L) ^ 2 ≤ 2 * d * (d - 1) := by
        nlinarith only [hsq, mul_nonneg (show 0 ≤ d by linarith) (sub_nonneg.mpr h2)]
      have hdexp : -d * (d - 1) / (2 * (P + C) * L) ≤ z := calc
        -d * (d - 1) / (2 * (P + C) * L) = -(2 * d * (d - 1)) / (4 * (P + C) * L) := by
          field_simp
          ring
        _ ≤ -((ε * L) ^ 2) / (4 * (P + C) * L) :=
          div_le_div_of_nonneg_right (neg_le_neg hdprod) (by positivity)
        _ = z := by
          dsimp [z]
          field_simp
      calc
        a i ≤ g * a s * Real.exp (-d * (d - 1) / (2 * (P + C) * L)) := hpeak i (hmem (hsub hi))
        _ ≤ g * S * Real.exp z := by
          gcongr
        _ = g * Real.exp z * S := by ring
    have hcard : (T.card : ℝ) ≤ C * L + 1 := by
      have hc : T.card ≤ r + 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
      have hcast : (T.card : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hc
      linarith
    calc
      ∑ i ∈ T, a i ≤ ∑ _i ∈ T, g * Real.exp z * S := Finset.sum_le_sum hpoint
      _ = (T.card : ℝ) * (g * Real.exp z * S) := by simp
      _ ≤ (C * L + 1) * (g * Real.exp z * S) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring

theorem peak_lower (μ : ℝ) (hμ : 1 ≤ μ) :
    Real.exp μ / (Real.exp 2 * Real.sqrt μ) ≤
      μ ^ (Nat.floor μ) / ((Nat.floor μ).factorial : ℝ) := by
  let m := Nat.floor μ
  change _ ≤ μ ^ m / (m.factorial : ℝ)
  have hu : 0 < μ := by linarith
  have hm : 1 ≤ m := (Nat.one_le_floor_iff μ).mpr hμ
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hle : (m : ℝ) ≤ μ := Nat.floor_le hu.le
  have hlt : μ < (m : ℝ) + 1 := Nat.lt_floor_add_one μ
  have hlog : Real.log (Stirling.stirlingSeq m) ≤ Real.log (Stirling.stirlingSeq 1) := by
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [hk]
    exact Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one,
    Real.log_div hmpos.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) hmpos.ne', Real.log_div (by positivity) (by positivity),
    Real.log_exp, Real.log_sqrt (by positivity)] at hlog
  have hmono := Real.log_le_log hmpos hle
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_sqrt hu.le,
    Real.log_div (by positivity) (by positivity), Real.log_pow]
  nlinarith [mul_le_mul_of_nonneg_left hmono hmpos.le]

private theorem least_prime_three (b : ℤ) (hb : b ≠ 0) (he : Even b) :
    3 ≤ sInf {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)} := by
  let S := {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)}
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (b.natAbs + 1)
  have hn : S.Nonempty := by
    refine ⟨q, hprime, ?_⟩
    intro h
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natCast_dvd.mp h)
    omega
  obtain ⟨hp, hnd⟩ : Nat.Prime (sInf S) ∧ ¬ ((sInf S : ℕ) : ℤ) ∣ b := Nat.sInf_mem hn
  have htwo : sInf S ≠ 2 := by
    intro h
    apply hnd
    rw [h]
    exact even_iff_two_dvd.mp he
  change 3 ≤ sInf S
  have := hp.two_le
  omega

private theorem weight_identity (p L v : ℝ) (r i : ℕ) (hp : 0 < p) (hi : i ≤ r) :
    v * (p ^ (r - i))⁻¹ * L ^ i / (i.factorial : ℝ) =
      (p ^ r)⁻¹ * v * ((p * L) ^ i / (i.factorial : ℝ)) := by
  have hs : p ^ r = p ^ (r - i) * p ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  rw [hs, mul_pow]
  field_simp

end KcSliceTail

open KcSliceTail in
theorem Conjectures.Goldbach.KcOmegaSliceSumTail : (by
  classical
  exact
    let P : ℤ → ℕ := fun b => sInf {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)}
    let gP : ℤ → ℝ := fun b => ((P b : ℝ) - 1)/((P b : ℝ) - 2)
    let w : ℤ → ℕ → ℝ := fun b h => if h = 0 then 1 else gP b
    ∀ b : ℤ, b ≠ 0 → Even b → ∀ C : ℝ, 1 ≤ C → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      let L2 : ℝ := Real.log (Real.log x)
      let μ : ℝ := (P b : ℝ) * L2
      1 ≤ μ →
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ C * L2 →
        let istar : ℕ := min r (Nat.floor μ)
        let a : ℕ → ℝ := fun i => w b (r - i) * ((P b : ℝ)^(r - i))⁻¹ * L2^i / (Nat.factorial i : ℝ)
        let Sr : ℝ := ∑ i ∈ Finset.range (r+1), a i
        (∀ i : ℕ, i ≤ r → let Δ : ℕ := (i - istar) + (istar - i); a i ≤ gP b * a istar * Real.exp (-(Δ:ℝ) * ((Δ:ℝ) - 1) / (2 * ((P b : ℝ) + C) * L2))) ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ 1 → (∑ i ∈ (Finset.range (r+1)).filter (fun i => ε * L2 < (((i - istar) + (istar - i) : ℕ) : ℝ)), a i) ≤ gP b * (C * L2 + 1) * Real.exp (-(ε^2 * L2) / (4 * ((P b : ℝ) + C))) * Sr) ∧
        ((P b : ℝ)^(r))⁻¹ ≤ Sr ∧
        (μ ≤ (r:ℝ) → ((P b : ℝ)^(r))⁻¹ * Real.exp μ / (Real.exp 2 * Real.sqrt μ) ≤ Sr)) := by
  classical
  intro P gP w b hb he C hC
  let p : ℝ := P b
  have hP : 3 ≤ p := by
    change (3 : ℝ) ≤ (P b : ℝ)
    exact_mod_cast (show 3 ≤ P b from least_prime_three b hb he)
  have hp : 0 < p := by linarith
  have hg : 1 ≤ gP b := by
    change 1 ≤ (p - 1) / (p - 2)
    apply (le_div_iff₀ (by linarith : 0 < p - 2)).2
    linarith
  have hw (j : ℕ) : 1 ≤ w b j ∧ w b j ≤ gP b := by
    by_cases hj : j = 0 <;> simp only [w, hj, ite_true, ite_false, le_refl, hg, and_self]
  refine ⟨Real.exp (Real.exp 4), ?_⟩
  intro x hx L μ hμ r _ hr s a S
  have hL : 4 ≤ L := by
    have h₁ := Real.log_le_log (Real.exp_pos _) hx
    rw [Real.log_exp] at h₁
    simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos _) h₁
  have hLpos : 0 < L := by linarith
  have hμpos : 0 < μ := by linarith
  have hs : s ≤ r := min_le_left _ _
  let K := (p ^ r)⁻¹
  let t (j : ℕ) := μ ^ j / (j.factorial : ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have ht (j : ℕ) : 0 ≤ t j := by dsimp [t]; positivity
  have hnormal (i : ℕ) (hi : i ≤ r) : a i = K * w b (r - i) * t i :=
    weight_identity p L (w b (r - i)) r i hp hi
  have hmul (i : ℕ) : 0 ≤ K * w b (r - i) :=
    mul_nonneg hK (zero_le_one.trans (hw _).1)
  have ha (i : ℕ) (hi : i ≤ r) : 0 ≤ a i := by
    rw [hnormal i hi]
    exact mul_nonneg (hmul _) (ht _)
  have hsingle (i : ℕ) (hi : i ≤ r) : a i ≤ S := by
    apply Finset.single_le_sum (f := a) (fun j hj => ha j (by simpa using hj))
    simpa using hi
  have hpeak (i : ℕ) (hi : i ≤ r) :
      let d := (i - s) + (s - i)
      a i ≤ gP b * a s * Real.exp (-(d : ℝ) * ((d : ℝ) - 1) / (2 * (p + C) * L)) := by
    intro d
    have hμD : μ ≤ (p + C) * L := by
      change p * L ≤ _
      nlinarith [mul_nonneg (by linarith : 0 ≤ C) hLpos.le]
    have hrD : (r : ℝ) ≤ (p + C) * L := by
      nlinarith [mul_nonneg hp.le hLpos.le]
    have hdec : t i ≤ t s * Real.exp (-(d : ℝ) * ((d : ℝ) - 1) / (2 * (p + C) * L)) := by
      simpa only [mul_assoc] using peak_decay μ ((p + C) * L) r i hμpos hμD hrD hi
    have hwg : w b (r - i) ≤ gP b * w b (r - s) :=
      (hw _).2.trans (le_mul_of_one_le_right (zero_le_one.trans hg) (hw _).1)
    calc
      a i = K * w b (r - i) * t i := hnormal i hi
      _ ≤ (K * (gP b * w b (r - s))) *
          (t s * Real.exp (-(d : ℝ) * ((d : ℝ) - 1) / (2 * (p + C) * L))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hwg hK) hdec (ht _)
          (mul_nonneg hK (mul_nonneg (zero_le_one.trans hg) (zero_le_one.trans (hw _).1)))
      _ = _ := by rw [hnormal s hs]; ring
  refine ⟨hpeak, tail_sum p C L (gP b) r s a hP hC hL hg hr hs ha hpeak, ?_, ?_⟩
  · calc
      K ≤ K * w b (r - 0) * t 0 := by
        simpa only [t, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
          using le_mul_of_one_le_right hK (hw (r - 0)).1
      _ = a 0 := (hnormal 0 (Nat.zero_le _)).symm
      _ ≤ S := hsingle 0 (Nat.zero_le _)
  · intro hμr
    let m := Nat.floor μ
    have hm : m ≤ r := Nat.floor_le_of_le hμr
    calc
      K * Real.exp μ / (Real.exp 2 * Real.sqrt μ) =
          K * (Real.exp μ / (Real.exp 2 * Real.sqrt μ)) := by ring
      _ ≤ K * t m := mul_le_mul_of_nonneg_left (peak_lower μ hμ) hK
      _ ≤ K * w b (r - m) * t m :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK (hw _).1) (ht _)
      _ = a m := (hnormal m hm).symm
      _ ≤ S := hsingle m hm
