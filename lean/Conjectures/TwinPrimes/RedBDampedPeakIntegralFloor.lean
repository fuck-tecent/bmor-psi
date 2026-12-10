import Mathlib
import Conjectures.TwinPrimes.RedBFiniteTwinsDampedCurvature

namespace RedBDampedPeakIntegralFloorCore

open MeasureTheory

noncomputable section

private def S (n : ℕ) (a : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range n, a i

private def E (n : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, a i * a j / ((i : ℝ) + (j : ℝ) + 1)

private theorem energy_nonneg (n : ℕ) :
    ∀ (a : ℕ → ℝ) (z : ℝ), 0 ≤ E n a - 2 * z * S n a + (n : ℝ) ^ 2 * z ^ 2 := by
  induction n with
  | zero => simp [E, S]
  | succ n ih =>
    intro a z
    let b (i : ℕ) := a i / ((i : ℝ) + (n : ℝ) + 1)
    let w (i : ℕ) := ((i : ℝ) - (n : ℝ)) * b i
    let B := S (n + 1) b
    let m := 2 * (n : ℝ) + 1
    have hm : 0 ≤ m := by dsimp [m]; positivity
    have hw : w n = 0 := by simp [w]
    have h₁ (i : ℕ) : a i - w i = m * b i := by
      dsimp [w, m, b]
      field_simp; ring
    have h₂ (i j : ℕ) :
        (a i * a j - w i * w j) / ((i : ℝ) + (j : ℝ) + 1) = m * b i * b j := by
      dsimp [w, m, b]
      field_simp; ring
    have hS : S (n + 1) a = S n w + m * B := by
      have h : S (n + 1) a - S (n + 1) w = m * B := by
        simp only [S, ← Finset.sum_sub_distrib, h₁, Finset.mul_sum, B]
      simpa [S, Finset.sum_range_succ, hw] using (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
    have hE : E (n + 1) a = E n w + m * B ^ 2 := by
      have h : E (n + 1) a - E (n + 1) w = m * B ^ 2 := by
        simp only [E, ← Finset.sum_sub_distrib, ← sub_div, h₂, ← Finset.mul_sum, B, S]
        rw [← Finset.sum_mul, ← Finset.mul_sum, pow_two]
        ring
      simpa [E, Finset.sum_range_succ, hw] using (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
    push_cast
    rw [hS, hE]
    calc
      _ = (E n w - 2 * z * S n w + (n : ℝ) ^ 2 * z ^ 2) + m * (B - z) ^ 2 := by
        dsimp [m]
        ring
      _ ≥ 0 := add_nonneg (ih w z) (mul_nonneg hm (sq_nonneg _))

private theorem sum_sq_le_energy {n : ℕ} (hn : 0 < n) (a : ℕ → ℝ) :
    S n a ^ 2 ≤ (n : ℝ) ^ 2 * E n a := by
  have hn' : 0 < (n : ℝ) ^ 2 := by exact pow_pos (Nat.cast_pos.mpr hn) _
  have h := mul_nonneg hn'.le (energy_nonneg n a (S n a / (n : ℝ) ^ 2))
  have he : (n : ℝ) ^ 2 * (E n a - 2 * (S n a / (n : ℝ) ^ 2) * S n a +
      (n : ℝ) ^ 2 * (S n a / (n : ℝ) ^ 2) ^ 2) = (n : ℝ) ^ 2 * E n a - S n a ^ 2 := by
    field_simp [hn'.ne']; ring
  exact sub_nonneg.mp (he ▸ h)

private theorem eval_one_sq_le (Q : Polynomial ℝ) {D : ℕ} (hQ : Q.natDegree ≤ D) :
    (Q.eval 1) ^ 2 ≤ ((D : ℝ) + 1) ^ 2 * ∫ x in (0 : ℝ)..1, (Q.eval x) ^ 2 := by
  let a := Q.coeff
  let f (i j : ℕ) (x : ℝ) := (a i * a j) * x ^ (i + j)
  have hs (x : ℝ) : Q.eval x = ∑ i ∈ Finset.range (D + 1), a i * x ^ i :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ) x
  have h1 : Q.eval 1 = S (D + 1) a := by simp [hs, S]
  have hf (i j : ℕ) : Continuous (f i j) := by dsimp [f]; fun_prop
  have hexpand (x : ℝ) : (Q.eval x) ^ 2 =
      ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1), f i j x := by
    rw [hs, pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum, f, pow_add]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hterm (i j : ℕ) : (∫ x in (0 : ℝ)..1, f i j x) =
      a i * a j / ((i : ℝ) + (j : ℝ) + 1) := by
    simp [f, intervalIntegral.integral_const_mul, integral_pow, Nat.cast_add, div_eq_mul_inv]
  have hI : (∫ x in (0 : ℝ)..1, (Q.eval x) ^ 2) = E (D + 1) a := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum]
    · unfold E
      exact Finset.sum_congr rfl fun i _ =>
        (intervalIntegral.integral_finsetSum fun j _ => (hf i j).intervalIntegrable _ _).trans
          (Finset.sum_congr rfl fun j _ => hterm i j)
    · intro i _
      exact (continuous_finsetSum _ fun j _ => hf i j).intervalIntegrable _ _
  rw [h1, hI]
  have h := sum_sq_le_energy (Nat.succ_pos D) a
  simpa [Nat.succ_eq_add_one] using h

private theorem eval_sq_le (Q : Polynomial ℝ) {D : ℕ} (hQ : Q.natDegree ≤ D)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (Q.eval v) ^ 2 ≤ ((D : ℝ) + 1) ^ 2 * ∫ x in (0 : ℝ)..1, (Q.eval x) ^ 2 := by
  let f (x : ℝ) := (Q.eval x) ^ 2
  have hf : Continuous f := Q.continuous.pow 2
  have hcomp (P : Polynomial ℝ) (hP : P.natDegree ≤ 1) :
      (Q.comp P).natDegree ≤ D :=
    Polynomial.natDegree_comp_le.trans <| by
      simpa using Nat.mul_le_mul hQ hP
  have hmul (a : ℝ) : (Polynomial.C a * Polynomial.X).natDegree ≤ 1 := by
    simpa using Polynomial.natDegree_mul_le (p := Polynomial.C a) (q := Polynomial.X)
  have hleft : f v ≤ ((D : ℝ) + 1) ^ 2 * ∫ x in (0 : ℝ)..1, f (v * x) := by
    simpa [f, Polynomial.eval_comp] using eval_one_sq_le _ (hcomp _ (hmul v))
  have hright : f v ≤ ((D : ℝ) + 1) ^ 2 * ∫ x in (0 : ℝ)..1, f (1 - (1 - v) * x) := by
    have hd : (Polynomial.C (1 : ℝ) - Polynomial.C (1 - v) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans <| max_le (by simp) (hmul (1 - v))
    simpa [f, Polynomial.eval_comp] using eval_one_sq_le _ (hcomp _ hd)
  have hl := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) f v
  have hr := intervalIntegral.smul_integral_comp_sub_mul (a := (0 : ℝ)) (b := 1) f (1 - v) 1
  simp only [smul_eq_mul, mul_zero, mul_one, sub_zero, sub_sub_cancel] at hl hr
  have hadd : (∫ x in (0 : ℝ)..v, f x) + (∫ x in v..1, f x) = ∫ x in (0 : ℝ)..1, f x :=
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)
  change f v ≤ ((D : ℝ) + 1) ^ 2 * ∫ x in (0 : ℝ)..1, f x
  calc
    f v = v * f v + (1 - v) * f v := by ring
    _ ≤ v * (((D : ℝ) + 1) ^ 2 * ∫ x in (0 : ℝ)..1, f (v * x)) +
          (1 - v) * (((D : ℝ) + 1) ^ 2 * ∫ x in (0 : ℝ)..1, f (1 - (1 - v) * x)) := add_le_add
        (mul_le_mul_of_nonneg_left hleft hv.1)
        (mul_le_mul_of_nonneg_left hright (sub_nonneg.mpr hv.2))
    _ = _ := by rw [← hadd, ← hl, ← hr]; ring

theorem integral_floor_of_peak
    (hpeak :
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X ≥ X₀,
        let L := Real.log (Real.log ((X : ℝ) + 16))
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 / L ∧
          c * (X : ℝ) / ((Real.log (X : ℝ)) ^ 2 * L ^ 2) ≤
            |∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
              (ArithmeticFunction.moebius (p + 2) : ℝ) * t ^ ArithmeticFunction.cardFactors (p + 2)|) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X ≥ X₀,
      let L := Real.log (Real.log ((X : ℝ) + 16))
      c * ((X : ℝ) * Real.log L / ((Real.log (X : ℝ)) ^ 2 * L ^ 3)) ^ 2 ≤
        ∫ u in (0 : ℝ)..1,
          (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
            (ArithmeticFunction.moebius (p + 2) : ℝ) *
              (u / L) ^ ArithmeticFunction.cardFactors (p + 2)) ^ 2 := by
  obtain ⟨c, hc, X₁, hX₁, hpeak⟩ := hpeak
  let M := max (Real.exp 1) (384 / c)
  let X₀ := max X₁ (Nat.ceil (Real.exp (Real.exp M)))
  refine ⟨(c / 24) ^ 2, by positivity, X₀, hX₁.trans (le_max_left _ _), ?_⟩
  intro X hX
  dsimp only
  let L := Real.log (Real.log ((X : ℝ) + 16))
  have hXlarge : Real.exp (Real.exp M) ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hX))
  have hX16 : 16 ≤ X := hX₁.trans ((le_max_left _ _).trans hX)
  have hXreal : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX16
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hlogX16 : 0 < Real.log ((X : ℝ) + 16) := Real.log_pos (by linarith)
  have hM : M ≤ L := by
    have h₁ := Real.log_le_log (Real.exp_pos (Real.exp M))
      (hXlarge.trans (show (X : ℝ) ≤ (X : ℝ) + 16 by linarith))
    rw [Real.log_exp] at h₁
    simpa [L] using Real.log_le_log (Real.exp_pos M) h₁
  have hLone : 1 ≤ L := Real.one_le_exp (by norm_num) |>.trans ((le_max_left _ _).trans hM)
  have hL : 0 < L := zero_lt_one.trans_le hLone
  have hlogL₁ : 1 ≤ Real.log L := by
    simpa using Real.log_le_log (Real.exp_pos 1) ((le_max_left _ _ : Real.exp 1 ≤ M).trans hM)
  have hlogL : 0 < Real.log L := zero_lt_one.trans_le hlogL₁
  let r := L / Real.log L
  let D := Nat.ceil (4 * r)
  let A := (X : ℝ) / (Real.log (X : ℝ) ^ 2 * L ^ 2)
  let H := A / r
  have hr₁ : 1 ≤ r := (le_div_iff₀ hlogL).2 (by
    linarith [Real.log_le_sub_one_of_pos hL])
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have hA : 0 < A := by dsimp [A]; positivity
  have hH : 0 < H := div_pos hA hr
  have hHA : H ≤ A := div_le_self hA.le hr₁
  have hHr : H * r = A := div_mul_cancel₀ _ hr.ne'
  have hHform : H = (X : ℝ) * Real.log L / (Real.log (X : ℝ) ^ 2 * L ^ 3) := by
    dsimp [H, A, r]
    field_simp [hlogX.ne', hL.ne', hlogL.ne']
  have hD : (D : ℝ) + 1 ≤ 6 * r := by
    have hd := Nat.ceil_lt_add_one (show 0 ≤ 4 * r by positivity)
    change (D : ℝ) < 4 * r + 1 at hd
    linarith
  let all := (Finset.Icc 1 X).filter Nat.Prime
  let k (p : ℕ) := ArithmeticFunction.cardFactors (p + 2)
  let a (p : ℕ) := (ArithmeticFunction.moebius (p + 2) : ℝ)
  let lo := all.filter fun p => k p ≤ D
  let hi := all.filter fun p => ¬ k p ≤ D
  let P (u : ℝ) := ∑ p ∈ all, a p * (u / L) ^ k p
  let Q : Polynomial ℝ := ∑ p ∈ lo, Polynomial.monomial (k p) (a p * (1 / L) ^ k p)
  let R (u : ℝ) := ∑ p ∈ hi, a p * (u / L) ^ k p
  have hQ : Q.natDegree ≤ D :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun p hp =>
      (Polynomial.natDegree_monomial_le _).trans (Finset.mem_filter.mp hp).2
  have hsplit (u : ℝ) : P u = Q.eval u + R u := by
    have hbase : 1 / L * u = u / L := by ring
    have hQeval : Q.eval u = ∑ p ∈ lo, a p * (u / L) ^ k p := by
      rw [show Q.eval u = (Polynomial.evalRingHom u) Q from rfl, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, mul_assoc, ← mul_pow, hbase]
    rw [hQeval]
    exact (Finset.sum_filter_add_sum_filter_not all (fun p => k p ≤ D)
      (fun p => a p * (u / L) ^ k p)).symm
  let T := (X : ℝ) * Real.exp (-4 * L)
  have hdamp : (1 / L) ^ D ≤ Real.exp (-4 * L) := by
    have hd := mul_le_mul_of_nonneg_right (Nat.le_ceil (4 * r)) hlogL.le
    have hlog : r * Real.log L = L := div_mul_cancel₀ _ hlogL.ne'
    calc
      (1 / L) ^ D = Real.exp (-((D : ℝ) * Real.log L)) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hL, one_div, inv_pow]
      _ ≤ _ := Real.exp_monotone (by linarith only [hd, hlog])
  have htail (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : |R u| ≤ T := by
    have hbase : 0 ≤ u / L := div_nonneg hu.1 hL.le
    have hcount : hi.card ≤ X := by
      calc
        hi.card ≤ all.card := Finset.card_filter_le _ _
        _ ≤ (Finset.Icc 1 X).card := Finset.card_filter_le _ _
        _ = X := by simp [Nat.card_Icc]
    calc
      |R u| ≤ ∑ p ∈ hi, |a p * (u / L) ^ k p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ hi, Real.exp (-4 * L) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpD : D ≤ k p := (lt_of_not_ge (Finset.mem_filter.mp hp).2).le
        have ha : |a p| ≤ 1 := by
          dsimp [a]
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := p + 2))
        have hL1 : 1 / L ≤ 1 := (div_le_iff₀ hL).2 (by simpa using hLone)
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hpD
        have hb : (u / L) ^ k p ≤ (1 / L) ^ D := by
          calc
            (u / L) ^ k p ≤ (1 / L) ^ k p :=
              pow_le_pow_left₀ hbase (div_le_div_of_nonneg_right hu.2 hL.le) _
            _ = (1 / L) ^ D * (1 / L) ^ d := by rw [hd, pow_add]
            _ ≤ (1 / L) ^ D * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hL1) (by positivity)
            _ = (1 / L) ^ D := mul_one _
        rw [abs_mul, abs_of_nonneg (pow_nonneg hbase _)]
        exact (mul_le_mul_of_nonneg_right ha (pow_nonneg hbase _)).trans
          (by simpa only [one_mul] using hb.trans hdamp)
      _ ≤ T := by
        simp only [Finset.sum_const, nsmul_eq_mul, T]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount) (Real.exp_nonneg _)
  have hT : T ≤ c * H / 24 := by
    have hlog : Real.log (X : ℝ) ^ 2 ≤ Real.exp (2 * L) := by
      rw [show 2 * L = (2 : ℕ) * L by norm_num, Real.exp_nat_mul]
      rw [show Real.exp L = Real.log ((X : ℝ) + 16) from Real.exp_log hlogX16]
      exact pow_le_pow_left₀ hlogX.le (Real.log_le_log (by positivity) (by linarith)) 2
    have hsmall : L ^ 3 * Real.exp (-2 * L) ≤ c / 24 := by
      have hfourth : (L / 2) ^ 4 ≤ Real.exp (2 * L) := by
        rw [show 2 * L = (4 : ℕ) * (L / 2) by push_cast; ring, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (L / 2)]) _
      have hscaled : L ^ 4 * Real.exp (-2 * L) ≤ 16 := by
        calc
          _ = 16 * ((L / 2) ^ 4 * Real.exp (-2 * L)) := by ring
          _ ≤ 16 * (Real.exp (2 * L) * Real.exp (-2 * L)) := by gcongr
          _ = 16 := by rw [← Real.exp_add]; simp
      have hlarge := (div_le_iff₀ hc).1 ((le_max_right _ _ : 384 / c ≤ M).trans hM)
      refine le_of_mul_le_mul_right ?_ hL
      calc
        _ = L ^ 4 * Real.exp (-2 * L) := by ring
        _ ≤ 16 := hscaled
        _ ≤ c / 24 * L := by nlinarith only [hlarge]
    rw [hHform]
    have hden : 0 < Real.log (X : ℝ) ^ 2 * L ^ 3 := by positivity
    rw [← mul_div_assoc, div_div, le_div_iff₀ (mul_pos hden (by norm_num))]
    calc
      T * ((Real.log (X : ℝ) ^ 2 * L ^ 3) * 24)
          ≤ (X : ℝ) * Real.exp (-4 * L) * ((Real.exp (2 * L) * L ^ 3) * 24) := by
        dsimp [T]
        gcongr
      _ = (X : ℝ) * (L ^ 3 * Real.exp (-2 * L)) * 24 := by
        have he : Real.exp (-4 * L) * Real.exp (2 * L) = Real.exp (-2 * L) := by
          rw [← Real.exp_add, show -4 * L + 2 * L = -2 * L by ring]
        rw [← he]
        ring
      _ ≤ (X : ℝ) * (c / 24) * 24 := by gcongr
      _ ≤ c * ((X : ℝ) * Real.log L) := by
        have hmul := mul_le_mul_of_nonneg_left hlogL₁ (show 0 ≤ c * (X : ℝ) by positivity)
        nlinarith only [hmul]
  obtain ⟨t, ht₀, ht₁, ht⟩ := hpeak X ((le_max_left _ _).trans hX)
  let u₀ := t * L
  have hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg ht₀ hL.le, (le_div_iff₀ hL).1 ht₁⟩
  have hpeakP : c * A ≤ |P u₀| := by
    simpa only [A, P, u₀, all, a, k, mul_div_assoc, mul_div_cancel_right₀ _ hL.ne'] using ht
  have hpeakQ : c * A / 2 ≤ |Q.eval u₀| := by
    have h := hpeakP.trans ((congrArg abs (hsplit u₀)).le.trans (abs_add_le _ _))
    have htA := mul_le_mul_of_nonneg_left hHA hc.le
    have hcA : 0 ≤ c * A := mul_nonneg hc.le hA.le
    linarith only [h, hT, htail u₀ hu₀, htA, hcA]
  let J := ∫ u in (0 : ℝ)..1, (Q.eval u) ^ 2
  have hJ₀ : 0 ≤ J := intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  have hJ : (c * H / 12) ^ 2 ≤ J := by
    have hq := (pow_le_pow_left₀ (by positivity) hpeakQ 2)
    rw [sq_abs] at hq
    have hbound := (hq.trans (eval_sq_le Q hQ hu₀)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hD 2) hJ₀)
    refine le_of_mul_le_mul_right ?_ (show 0 < (6 * r) ^ 2 by positivity)
    calc
      _ = (c * A / 2) ^ 2 := by rw [← hHr]; ring
      _ ≤ J * (6 * r) ^ 2 := by simpa [J, mul_comm] using hbound
  have hCQ : Continuous fun u : ℝ => (Q.eval u) ^ 2 := Q.continuous.pow 2
  have hCR : Continuous fun u : ℝ => (R u) ^ 2 := by unfold R; fun_prop
  have hCP : Continuous fun u : ℝ => (P u) ^ 2 := by unfold P; fun_prop
  have hRint : (∫ u in (0 : ℝ)..1, (R u) ^ 2) ≤ (c * H / 24) ^ 2 := by
    have h : (∫ u in (0 : ℝ)..1, (R u) ^ 2) ≤ ∫ _u in (0 : ℝ)..1, (c * H / 24) ^ 2 :=
      intervalIntegral.integral_mono_on (by norm_num)
        (hCR.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        (fun u hu => by simpa only [sq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) ((htail u hu).trans hT) 2)
    simpa [intervalIntegral.integral_const] using h
  have hCQ_half : Continuous fun u : ℝ => (1 / 2 : ℝ) * (Q.eval u) ^ 2 := continuous_const.mul hCQ
  have hI : (∫ u in (0 : ℝ)..1, ((1 / 2 : ℝ) * (Q.eval u) ^ 2 - (R u) ^ 2)) ≤
      ∫ u in (0 : ℝ)..1, (P u) ^ 2 :=
    intervalIntegral.integral_mono_on (by norm_num)
      ((hCQ_half.sub hCR).intervalIntegrable _ _) (hCP.intervalIntegrable _ _)
      (fun u _ => by rw [hsplit]; nlinarith only [sq_nonneg (Q.eval u + 2 * R u)])
  rw [intervalIntegral.integral_sub (hCQ_half.intervalIntegrable _ _)
    (hCR.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at hI
  change (c / 24) ^ 2 * ((X : ℝ) * Real.log L / (Real.log (X : ℝ) ^ 2 * L ^ 3)) ^ 2 ≤
    ∫ u in (0 : ℝ)..1, (P u) ^ 2
  rw [← hHform]
  calc
    _ = (1 / 2 : ℝ) * (c * H / 12) ^ 2 - (c * H / 24) ^ 2 := by ring
    _ ≤ (1 / 2 : ℝ) * J - (∫ u in (0 : ℝ)..1, (R u) ^ 2) := by linarith only [hJ, hRint]
    _ ≤ _ := hI

end

end RedBDampedPeakIntegralFloorCore

theorem Conjectures.TwinPrimes.RedBDampedPeakIntegralFloor : (by
  classical
  exact
    let P := fun (X : ℕ) (u : ℝ) =>
      let L := Real.log (Real.log ((X : ℝ)+16))
      ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
        (ArithmeticFunction.moebius (p+2) : ℝ)*(u/L)^ArithmeticFunction.cardFactors (p+2)
    (∃ B : ℕ, ∀ p>B, p.Prime → ¬(p+2).Prime) →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X ≥ X₀,
        let L := Real.log (Real.log ((X : ℝ)+16))
        c*((X : ℝ)*Real.log L/((Real.log (X : ℝ))^2*L^3))^2 ≤
          ∫ u in (0:ℝ)..1, (P X u)^2) := by
  classical
  dsimp only
  intro hfin
  exact RedBDampedPeakIntegralFloorCore.integral_floor_of_peak
    (Conjectures.TwinPrimes.RedBFiniteTwinsDampedCurvature hfin)
