import Mathlib

namespace Er6Aux

lemma adj_id {n : Type} [Fintype n] [DecidableEq n] (S : Matrix n n ℤ) (w : n → ℤ) (c : n) :
    S.det * w c = ∑ r, S.adjugate c r * (S.mulVec w) r := by
  have h : (S.adjugate * S).mulVec w = (S.det • (1 : Matrix n n ℤ)).mulVec w := by
    rw [Matrix.adjugate_mul]
  rw [← Matrix.mulVec_mulVec] at h
  have h2 := congrFun h c
  have h3 : (S.det • (1 : Matrix n n ℤ)).mulVec w c = S.det * w c := by
    simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply]
  rw [h3] at h2
  rw [← h2]
  rfl

lemma row_sum (d : ℕ) (c : ℕ → ℤ) (u v : ℤ) (s : ℕ) (hs : s < d) :
    ∑ k ∈ Finset.range (2 * d), (if s ≤ k ∧ k ≤ s + d then c (k - s) else 0) * (u ^ (2 * d - 1 - k) * v ^ k)
      = u ^ (d - 1 - s) * v ^ s * ∑ j ∈ Finset.range (d + 1), c j * u ^ (d - j) * v ^ j := by
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hf : (Finset.range (2 * d)).filter (fun k => s ≤ k ∧ k ≤ s + d) = Finset.Ico s (s + d + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hf, Finset.sum_Ico_eq_sum_range]
  have e0 : s + d + 1 - s = d + 1 := by omega
  rw [e0, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have e1 : s + j - s = j := by omega
  have e2 : 2 * d - 1 - (s + j) = (d - 1 - s) + (d - j) := by omega
  rw [e1, e2, pow_add, pow_add]
  ring

lemma pow_bd (x y m F f : ℤ) (hx : |x| ≤ m) (hy : |y| ≤ m) (hf : |f| ≤ F) (i j k : ℕ)
    (hk : i + j = k) : |x ^ i * y ^ j * f| ≤ m ^ k * F := by
  subst hk
  rw [abs_mul, abs_mul, abs_pow, abs_pow, pow_add]
  have hm : 0 ≤ m := le_trans (abs_nonneg x) hx
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx i)
    (pow_le_pow_left₀ (abs_nonneg y) hy j) (pow_nonneg (abs_nonneg y) j) (pow_nonneg hm i)) hf
    (abs_nonneg f) (mul_nonneg (pow_nonneg hm i) (pow_nonneg hm j))

lemma form_bd (d : ℕ) (c : ℕ → ℤ) (u v m Mz : ℤ) (hu : |u| ≤ m) (hv : |v| ≤ m)
    (hc : ∀ j, j ≤ d → |c j| ≤ Mz) :
    |∑ j ∈ Finset.range (d + 1), c j * u ^ (d - j) * v ^ j| ≤ ((d + 1 : ℕ) : ℤ) * (Mz * m ^ d) := by
  have hm : 0 ≤ m := le_trans (abs_nonneg u) hu
  calc |∑ j ∈ Finset.range (d + 1), c j * u ^ (d - j) * v ^ j|
      ≤ ∑ j ∈ Finset.range (d + 1), |c j * u ^ (d - j) * v ^ j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (d + 1), Mz * m ^ d := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j ≤ d := by
          have := Finset.mem_range.mp hj
          omega
        rw [abs_mul, abs_mul, abs_pow, abs_pow]
        have e : m ^ d = m ^ (d - j) * m ^ j := by
          rw [← pow_add]
          congr 1
          omega
        rw [e, mul_assoc]
        exact mul_le_mul (hc j hj') (mul_le_mul (pow_le_pow_left₀ (abs_nonneg u) hu _)
          (pow_le_pow_left₀ (abs_nonneg v) hv _) (pow_nonneg (abs_nonneg v) _) (pow_nonneg hm _))
          (mul_nonneg (pow_nonneg (abs_nonneg u) _) (pow_nonneg (abs_nonneg v) _))
          (le_trans (abs_nonneg _) (hc j hj'))
    _ = ((d + 1 : ℕ) : ℤ) * (Mz * m ^ d) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma final_bd (d M q m : ℕ) (hd : 2 ≤ d) (hM : 1 ≤ M) (hq : 1 ≤ q) (hm : 1 ≤ m)
    (h1 : m ^ d ≤ (2 * d) * ((2 * d).factorial * M ^ (2 * d)) * q)
    (h2 : q ≤ (d + 1) * (M * m ^ d)) :
    |Real.log (q : ℝ) - (d : ℝ) * Real.log (m : ℝ)|
      ≤ (2 * (d : ℝ) + Real.log ((2 * d).factorial : ℝ)) * (1 + Real.log (M : ℝ)) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 : (0 : ℝ) < d := by linarith
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hfR : (1 : ℝ) ≤ ((2 * d).factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (2 * d))
  have hf0 : (0 : ℝ) < ((2 * d).factorial : ℝ) := by linarith
  have L0 : 0 ≤ Real.log ((2 * d).factorial : ℝ) := Real.log_nonneg hfR
  have lM0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hMR
  have hlogd1 : Real.log ((d : ℝ) + 1) ≤ d := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < d + 1 by linarith)
    linarith
  have hlog2d : Real.log (2 * (d : ℝ)) ≤ 2 * d := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * d by linarith)
    linarith
  have hMp : (0 : ℝ) < (M : ℝ) ^ (2 * d) := pow_pos hM0 _
  have hmp : (0 : ℝ) < (m : ℝ) ^ d := pow_pos hm0 _
  have h1' : (m : ℝ) ^ d ≤ (2 * (d : ℝ)) * (((2 * d).factorial : ℝ) * (M : ℝ) ^ (2 * d)) * q := by
    exact_mod_cast h1
  have h2' : (q : ℝ) ≤ ((d : ℝ) + 1) * ((M : ℝ) * (m : ℝ) ^ d) := by
    exact_mod_cast h2
  have e1 := Real.log_le_log hmp h1'
  have e2 := Real.log_le_log hq0 h2'
  have h2d0 : (2 * (d : ℝ)) ≠ 0 := by linarith
  have hd10 : ((d : ℝ) + 1) ≠ 0 := by linarith
  have hx1 : Real.log ((2 * (d : ℝ)) * (((2 * d).factorial : ℝ) * (M : ℝ) ^ (2 * d)) * q)
      = Real.log (2 * (d : ℝ)) + (Real.log ((2 * d).factorial : ℝ) + ((2 * d : ℕ) : ℝ) * Real.log (M : ℝ))
        + Real.log (q : ℝ) := by
    rw [Real.log_mul (mul_ne_zero h2d0 (mul_ne_zero hf0.ne' hMp.ne')) hq0.ne',
      Real.log_mul h2d0 (mul_ne_zero hf0.ne' hMp.ne'),
      Real.log_mul hf0.ne' hMp.ne', Real.log_pow]
  have hx2 : Real.log (((d : ℝ) + 1) * ((M : ℝ) * (m : ℝ) ^ d))
      = Real.log ((d : ℝ) + 1) + (Real.log (M : ℝ) + (d : ℝ) * Real.log (m : ℝ)) := by
    rw [Real.log_mul hd10 (mul_ne_zero hM0.ne' hmp.ne'), Real.log_mul hM0.ne' hmp.ne', Real.log_pow]
  rw [hx1, Real.log_pow] at e1
  rw [hx2] at e2
  push_cast at e1
  have hprod := mul_nonneg L0 lM0
  have hprod2 := mul_nonneg (show (0 : ℝ) ≤ 2 * d - 1 by linarith) lM0
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

lemma rad_bd (d M n : ℕ) (hd : 2 ≤ d) (hM : 1 ≤ M) (hn : n ≠ 0)
    (h : n ≤ (2 * d).factorial * M ^ (2 * d)) :
    (n.primeFactors).sum (fun p => Real.log (p : ℝ))
      ≤ (2 * (d : ℝ) + Real.log ((2 * d).factorial : ℝ)) * (1 + Real.log (M : ℝ)) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hfR : (1 : ℝ) ≤ ((2 * d).factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (2 * d))
  have hf0 : (0 : ℝ) < ((2 * d).factorial : ℝ) := by linarith
  have L0 : 0 ≤ Real.log ((2 * d).factorial : ℝ) := Real.log_nonneg hfR
  have lM0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hMR
  have hMp : (0 : ℝ) < (M : ℝ) ^ (2 * d) := pow_pos hM0 _
  have e : ∑ p ∈ n.primeFactors, Real.log (p : ℝ) = Real.log (∏ p ∈ n.primeFactors, (p : ℝ)) := by
    symm
    apply Real.log_prod
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hP1 : 1 ≤ ∏ p ∈ n.primeFactors, p :=
    Nat.succ_le_of_lt (Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos))
  have hP2 : ∏ p ∈ n.primeFactors, p ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
  have hP1R : (0 : ℝ) < ∏ p ∈ n.primeFactors, (p : ℝ) := by
    have : (1 : ℝ) ≤ ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) := by exact_mod_cast hP1
    push_cast at this
    linarith
  have hP2R : ∏ p ∈ n.primeFactors, (p : ℝ) ≤ ((2 * d).factorial : ℝ) * (M : ℝ) ^ (2 * d) := by
    have : ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) ≤ (((2 * d).factorial * M ^ (2 * d) : ℕ) : ℝ) := by
      exact_mod_cast le_trans hP2 h
    push_cast at this
    exact this
  have e1 := Real.log_le_log hP1R hP2R
  rw [Real.log_mul hf0.ne' hMp.ne', Real.log_pow] at e1
  push_cast at e1
  rw [e]
  have hprod := mul_nonneg L0 lM0
  nlinarith

def wv (d : ℕ) (u v : ℤ) : Fin (2 * d) → ℤ := fun c => u ^ (2 * d - 1 - c.val) * v ^ c.val

lemma part1 (d : ℕ) (a b : ℕ → ℤ) (u v : ℤ) (hd : 2 ≤ d)
    (S : Matrix (Fin (2 * d)) (Fin (2 * d)) ℤ)
    (hS : S = fun r c =>
      if r.val < d then
        if r.val ≤ c.val ∧ c.val ≤ r.val + d then a (c.val - r.val) else 0
      else
        if r.val - d ≤ c.val ∧ c.val ≤ r.val - d + d then b (c.val - (r.val - d)) else 0)
    (F0v F1v : ℤ)
    (hF0 : F0v = ∑ j ∈ Finset.range (d + 1), a j * u ^ (d - j) * v ^ j)
    (hF1 : F1v = ∑ j ∈ Finset.range (d + 1), b j * u ^ (d - j) * v ^ j)
    (hres : S.det ≠ 0) (hg : Int.gcd u v = 1) (M : ℕ)
    (hM : M = (Finset.range (d + 1)).sup (fun j => max (a j).natAbs (b j).natAbs)) :
    Int.gcd F0v F1v ∣ S.det.natAbs ∧
    |Real.log ((max (F0v.natAbs / Int.gcd F0v F1v) (F1v.natAbs / Int.gcd F0v F1v) : ℕ) : ℝ)
        - (d : ℝ) * Real.log ((max u.natAbs v.natAbs : ℕ) : ℝ)|
      ≤ (2 * (d : ℝ) + Real.log ((2 * d).factorial : ℝ)) * (1 + Real.log (M : ℝ)) ∧
    (S.det.natAbs.primeFactors).sum (fun p => Real.log (p : ℝ))
      ≤ (2 * (d : ℝ) + Real.log ((2 * d).factorial : ℝ)) * (1 + Real.log (M : ℝ)) := by
  have haM : ∀ j, j ≤ d → |a j| ≤ (M : ℤ) := by
    intro j hj
    have h1 : (a j).natAbs ≤ M := by
      rw [hM]
      exact le_trans (le_max_left _ _)
        (Finset.le_sup (f := fun j => max (a j).natAbs (b j).natAbs) (Finset.mem_range.mpr (by omega)))
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1
  have hbM : ∀ j, j ≤ d → |b j| ≤ (M : ℤ) := by
    intro j hj
    have h1 : (b j).natAbs ≤ M := by
      rw [hM]
      exact le_trans (le_max_right _ _)
        (Finset.le_sup (f := fun j => max (a j).natAbs (b j).natAbs) (Finset.mem_range.mpr (by omega)))
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1
  have hSM : ∀ r c, |S r c| ≤ (M : ℤ) := by
    intro r c
    rw [hS]
    dsimp only
    split_ifs with h1 h2 h3
    · exact haM _ (by omega)
    · simp
    · exact hbM _ (by omega)
    · simp
  have hdetB : ∀ T : Matrix (Fin (2 * d)) (Fin (2 * d)) ℤ, (∀ r c, |T r c| ≤ (M : ℤ)) →
      |T.det| ≤ ((2 * d).factorial : ℤ) * (M : ℤ) ^ (2 * d) := by
    intro T hT
    have := Matrix.det_le (A := T) (abv := AbsoluteValue.abs) (x := (M : ℤ)) hT
    simpa [Fintype.card_fin, nsmul_eq_mul] using this
  have hdet := hdetB S hSM
  have hM1 : 1 ≤ M := by
    by_contra hcon
    have h0 : M = 0 := by omega
    rw [h0] at hdet
    have hz : ((0 : ℕ) : ℤ) ^ (2 * d) = 0 := by
      rw [Nat.cast_zero]
      exact zero_pow (by omega)
    rw [hz, mul_zero] at hdet
    exact hres (abs_nonpos_iff.mp hdet)
  have hB0 : (0 : ℤ) ≤ ((2 * d).factorial : ℤ) * (M : ℤ) ^ (2 * d) := by positivity
  have hadj : ∀ c r, |S.adjugate c r| ≤ ((2 * d).factorial : ℤ) * (M : ℤ) ^ (2 * d) := by
    intro c r
    rw [Matrix.adjugate_apply]
    apply hdetB
    intro i j
    rw [Matrix.updateRow_apply]
    split_ifs with h
    · rw [Pi.single_apply]
      split_ifs
      · simp only [abs_one]
        exact_mod_cast hM1
      · simp
    · exact hSM i j
  have hrow : ∀ r : Fin (2 * d), (S.mulVec (wv d u v)) r =
      if r.val < d then u ^ (d - 1 - r.val) * v ^ r.val * F0v
      else u ^ (d - 1 - (r.val - d)) * v ^ (r.val - d) * F1v := by
    intro r
    have hr := r.isLt
    by_cases h : r.val < d
    · rw [if_pos h]
      have key : ∑ c : Fin (2 * d), S r c * wv d u v c = ∑ k ∈ Finset.range (2 * d),
          (if r.val ≤ k ∧ k ≤ r.val + d then a (k - r.val) else 0) * (u ^ (2 * d - 1 - k) * v ^ k) := by
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro c _
        rw [hS]
        simp only [if_pos h, wv]
      show ∑ c : Fin (2 * d), S r c * wv d u v c = _
      rw [key, row_sum d a u v r.val h, hF0]
    · rw [if_neg h]
      have key : ∑ c : Fin (2 * d), S r c * wv d u v c = ∑ k ∈ Finset.range (2 * d),
          (if r.val - d ≤ k ∧ k ≤ r.val - d + d then b (k - (r.val - d)) else 0)
            * (u ^ (2 * d - 1 - k) * v ^ k) := by
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro c _
        rw [hS]
        simp only [if_neg h, wv]
      show ∑ c : Fin (2 * d), S r c * wv d u v c = _
      rw [key, row_sum d b u v (r.val - d) (by omega), hF1]
  have hgF0 : ((Int.gcd F0v F1v : ℕ) : ℤ) ∣ F0v := Int.gcd_dvd_left _ _
  have hgF1 : ((Int.gcd F0v F1v : ℕ) : ℤ) ∣ F1v := Int.gcd_dvd_right _ _
  have hgrow : ∀ r, ((Int.gcd F0v F1v : ℕ) : ℤ) ∣ (S.mulVec (wv d u v)) r := by
    intro r
    rw [hrow r]
    split_ifs
    · exact dvd_mul_of_dvd_right hgF0 _
    · exact dvd_mul_of_dvd_right hgF1 _
  have hgcol : ∀ c, ((Int.gcd F0v F1v : ℕ) : ℤ) ∣ S.det * wv d u v c := by
    intro c
    rw [adj_id S (wv d u v) c]
    exact Finset.dvd_sum (fun r _ => dvd_mul_of_dvd_right (hgrow r) _)
  have h2d : 0 < 2 * d := by omega
  have h2d1 : 2 * d - 1 < 2 * d := by omega
  have hw0 : wv d u v ⟨0, h2d⟩ = u ^ (2 * d - 1) := by simp [wv]
  have hw1 : wv d u v ⟨2 * d - 1, h2d1⟩ = v ^ (2 * d - 1) := by simp [wv]
  have hc0 := hgcol ⟨0, h2d⟩
  have hc1 := hgcol ⟨2 * d - 1, h2d1⟩
  rw [hw0] at hc0
  rw [hw1] at hc1
  have hcop : IsCoprime (u ^ (2 * d - 1)) (v ^ (2 * d - 1)) :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hg).pow
  obtain ⟨s, t, hst⟩ := hcop
  have hgdet : ((Int.gcd F0v F1v : ℕ) : ℤ) ∣ S.det := by
    have e : S.det = s * (S.det * u ^ (2 * d - 1)) + t * (S.det * v ^ (2 * d - 1)) := by
      linear_combination (-S.det) * hst
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right hc0 _) (dvd_mul_of_dvd_right hc1 _)
  have hgnat : Int.gcd F0v F1v ∣ S.det.natAbs := Int.natCast_dvd.mp hgdet
  have hdn : S.det.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hres
  have hgpos : 0 < Int.gcd F0v F1v := Nat.pos_of_dvd_of_pos hgnat (Nat.pos_of_ne_zero hdn)
  have hgle : Int.gcd F0v F1v ≤ S.det.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hdn) hgnat
  have hdetN : S.det.natAbs ≤ (2 * d).factorial * M ^ (2 * d) := by
    zify
    exact hdet
  refine ⟨hgnat, ?_, rad_bd d M _ hd hM1 hdn hdetN⟩
  obtain ⟨mz, hmz⟩ : ∃ mz : ℤ, mz = max |u| |v| := ⟨_, rfl⟩
  obtain ⟨Fz, hFz⟩ : ∃ Fz : ℤ, Fz = max |F0v| |F1v| := ⟨_, rfl⟩
  have hu : |u| ≤ mz := by rw [hmz]; exact le_max_left _ _
  have hv : |v| ≤ mz := by rw [hmz]; exact le_max_right _ _
  have hf0 : |F0v| ≤ Fz := by rw [hFz]; exact le_max_left _ _
  have hf1 : |F1v| ≤ Fz := by rw [hFz]; exact le_max_right _ _
  have hFzb : Fz ≤ ((d + 1 : ℕ) : ℤ) * ((M : ℤ) * mz ^ d) := by
    rw [hFz]
    refine max_le ?_ ?_
    · rw [hF0]; exact form_bd d a u v mz M hu hv haM
    · rw [hF1]; exact form_bd d b u v mz M hu hv hbM
  have hmz1 : 1 ≤ mz := by
    have hne : u ≠ 0 ∨ v ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [hcon.1, hcon.2] at hg
      simp at hg
    rcases hne with h | h
    · exact le_trans (Int.one_le_abs h) hu
    · exact le_trans (Int.one_le_abs h) hv
  have hrowb : ∀ r, |(S.mulVec (wv d u v)) r| ≤ mz ^ (d - 1) * Fz := by
    intro r
    have hr := r.isLt
    rw [hrow r]
    split_ifs with h
    · exact pow_bd u v mz Fz F0v hu hv hf0 _ _ _ (by omega)
    · exact pow_bd u v mz Fz F1v hu hv hf1 _ _ _ (by omega)
  have key : ∀ c, |S.det| * |wv d u v c| ≤
      ((2 * d : ℕ) : ℤ) * ((((2 * d).factorial : ℤ) * (M : ℤ) ^ (2 * d)) * (mz ^ (d - 1) * Fz)) := by
    intro c
    rw [← abs_mul, adj_id S (wv d u v) c]
    calc |∑ r, S.adjugate c r * (S.mulVec (wv d u v)) r|
        ≤ ∑ r, |S.adjugate c r * (S.mulVec (wv d u v)) r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin (2 * d), (((2 * d).factorial : ℤ) * (M : ℤ) ^ (2 * d)) * (mz ^ (d - 1) * Fz) :=
          Finset.sum_le_sum (fun r _ => by
            rw [abs_mul]
            exact mul_le_mul (hadj c r) (hrowb r) (abs_nonneg _) hB0)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : 0 < mz ^ (d - 1) := pow_pos (by linarith) _
  have epow : mz ^ (2 * d - 1) = mz ^ (d - 1) * mz ^ d := by
    rw [← pow_add]
    congr 1
    omega
  have hk : |S.det| * mz ^ (2 * d - 1) ≤
      ((2 * d : ℕ) : ℤ) * ((((2 * d).factorial : ℤ) * (M : ℤ) ^ (2 * d)) * (mz ^ (d - 1) * Fz)) := by
    rcases le_total |u| |v| with h | h
    · have hm' : mz = |v| := by rw [hmz]; exact max_eq_right h
      have k1 := key ⟨2 * d - 1, h2d1⟩
      rw [hw1, abs_pow] at k1
      rw [hm']
      rw [hm'] at k1
      exact k1
    · have hm' : mz = |u| := by rw [hmz]; exact max_eq_left h
      have k1 := key ⟨0, h2d⟩
      rw [hw0, abs_pow] at k1
      rw [hm']
      rw [hm'] at k1
      exact k1
  rw [epow] at hk
  have hmain : |S.det| * mz ^ d ≤
      ((2 * d : ℕ) : ℤ) * (((2 * d).factorial : ℤ) * (M : ℤ) ^ (2 * d)) * Fz := by
    have h3 : mz ^ (d - 1) * (|S.det| * mz ^ d) ≤
        mz ^ (d - 1) * (((2 * d : ℕ) : ℤ) * (((2 * d).factorial : ℤ) * (M : ℤ) ^ (2 * d)) * Fz) := by
      calc mz ^ (d - 1) * (|S.det| * mz ^ d) = |S.det| * (mz ^ (d - 1) * mz ^ d) := by ring
        _ ≤ _ := hk
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 hpos
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = max u.natAbs v.natAbs := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ, F = max F0v.natAbs F1v.natAbs := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ, g = Int.gcd F0v F1v := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = max (F0v.natAbs / g) (F1v.natAbs / g) := ⟨_, rfl⟩
  rw [← hgdef] at hgpos hgle
  rw [← hgdef, ← hq, ← hm]
  have hmc : (m : ℤ) = mz := by
    rw [hm, hmz, Nat.cast_max, Int.natCast_natAbs, Int.natCast_natAbs]
  have hFc : (F : ℤ) = Fz := by
    rw [hF, hFz, Nat.cast_max, Int.natCast_natAbs, Int.natCast_natAbs]
  have hdc : (S.det.natAbs : ℤ) = |S.det| := Int.natCast_natAbs _
  have hFgq : F = g * q := by
    have d0 : g ∣ F0v.natAbs := by rw [hgdef]; exact Nat.gcd_dvd_left _ _
    have d1 : g ∣ F1v.natAbs := by rw [hgdef]; exact Nat.gcd_dvd_right _ _
    rw [hF, hq, ← Nat.mul_max_mul_left, Nat.mul_div_cancel' d0, Nat.mul_div_cancel' d1]
  have hm1 : 1 ≤ m := by
    have : (1 : ℤ) ≤ (m : ℤ) := by rw [hmc]; exact hmz1
    exact_mod_cast this
  have N1 : g * m ^ d ≤ (2 * d) * ((2 * d).factorial * M ^ (2 * d)) * F := by
    have : ((g * m ^ d : ℕ) : ℤ) ≤ (((2 * d) * ((2 * d).factorial * M ^ (2 * d)) * F : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul (2 * d * _) F, Nat.cast_mul (2 * d) _,
        Nat.cast_mul _ (M ^ (2 * d)), Nat.cast_pow, hmc, hFc]
      refine le_trans ?_ hmain
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
      rw [← hdc]
      exact_mod_cast hgle
    exact_mod_cast this
  have N2 : F ≤ (d + 1) * (M * m ^ d) := by
    have : ((F : ℕ) : ℤ) ≤ (((d + 1) * (M * m ^ d) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul M, Nat.cast_pow, hmc, hFc]
      exact hFzb
    exact_mod_cast this
  have hq1 : 1 ≤ q := by
    by_contra hcon
    have h0 : q = 0 := by omega
    rw [hFgq, h0, mul_zero, mul_zero] at N1
    have : 0 < g * m ^ d := Nat.mul_pos hgpos (pow_pos hm1 d)
    omega
  have Q1 : m ^ d ≤ (2 * d) * ((2 * d).factorial * M ^ (2 * d)) * q := by
    rw [hFgq] at N1
    have h3 : g * m ^ d ≤ g * ((2 * d) * ((2 * d).factorial * M ^ (2 * d)) * q) := by
      calc g * m ^ d ≤ _ := N1
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h3 hgpos
  have Q2 : q ≤ (d + 1) * (M * m ^ d) := by
    rw [hFgq] at N2
    exact le_trans (Nat.le_mul_of_pos_left q hgpos) N2
  exact final_bd d M q m hd hM1 hq1 hm1 Q1 Q2

lemma part2 (α : Type) (d : ℕ) (hd : 2 ≤ d) (Hi R : ℝ) (h c : α → ℝ) (f : α → α)
    (hR : 0 ≤ R * Hi)
    (hstep : ∀ x, |h (f x) - (d : ℝ) * h x| ≤ R * Hi)
    (hlim : ∀ x, Filter.Tendsto (fun n : ℕ => h ((f^[n]) x) / ((d : ℝ) ^ n))
      Filter.atTop (nhds (c x))) (P : α) :
    |h P - c P| ≤ R / ((d : ℝ) - 1) * Hi := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hdpos : (0 : ℝ) < d := by linarith
  have hdm : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have key : ∀ n : ℕ, |h ((f^[n]) P) / ((d : ℝ) ^ n) - h P|
      ≤ R * Hi / ((d : ℝ) - 1) * (1 - 1 / (d : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := hstep ((f^[n]) P)
      rw [Function.iterate_succ_apply']
      have hpow : (0 : ℝ) < (d : ℝ) ^ n := pow_pos hdpos n
      have hpow1 : (0 : ℝ) < (d : ℝ) ^ (n + 1) := pow_pos hdpos (n + 1)
      have e : h (f ((f^[n]) P)) / (d : ℝ) ^ (n + 1) - h P
          = (h (f ((f^[n]) P)) - d * h ((f^[n]) P)) / (d : ℝ) ^ (n + 1)
            + (h ((f^[n]) P) / (d : ℝ) ^ n - h P) := by
        field_simp
        ring
      rw [e]
      have h1 : |(h (f ((f^[n]) P)) - d * h ((f^[n]) P)) / (d : ℝ) ^ (n + 1)|
          ≤ R * Hi / (d : ℝ) ^ (n + 1) := by
        rw [abs_div, abs_of_pos hpow1]
        exact div_le_div_of_nonneg_right hs hpow1.le
      have e2 : R * Hi / ((d : ℝ) - 1) * (1 - 1 / (d : ℝ) ^ (n + 1))
          = R * Hi / (d : ℝ) ^ (n + 1) + R * Hi / ((d : ℝ) - 1) * (1 - 1 / (d : ℝ) ^ n) := by
        have hne : (d : ℝ) - 1 ≠ 0 := hdm.ne'
        field_simp
        ring
      rw [e2]
      exact (abs_add_le _ _).trans (add_le_add h1 ih)
  have hle : ∀ n : ℕ, |h ((f^[n]) P) / ((d : ℝ) ^ n) - h P| ≤ R * Hi / ((d : ℝ) - 1) := by
    intro n
    refine (key n).trans (mul_le_of_le_one_right (div_nonneg hR hdm.le) ?_)
    have : (0 : ℝ) ≤ 1 / (d : ℝ) ^ n := by positivity
    linarith
  have ht : Filter.Tendsto (fun n : ℕ => |h ((f^[n]) P) / ((d : ℝ) ^ n) - h P|) Filter.atTop
      (nhds |c P - h P|) := ((hlim P).sub_const (h P)).abs
  have hfin := le_of_tendsto' ht hle
  rw [abs_sub_comm]
  calc |c P - h P| ≤ R * Hi / ((d : ℝ) - 1) := hfin
    _ = R / ((d : ℝ) - 1) * Hi := by ring

end Er6Aux

theorem Conjectures.Erdos.Ms19SylvesterResultantBezoutAndCanonicalHeight : ((∀ (d : ℕ) (a b : ℕ → ℤ) (u v : ℤ),
  2 ≤ d →
  let F0 : ℤ → ℤ → ℤ := fun x y =>
    (Finset.range (d + 1)).sum (fun j => a j * x ^ (d - j) * y ^ j)
  let F1 : ℤ → ℤ → ℤ := fun x y =>
    (Finset.range (d + 1)).sum (fun j => b j * x ^ (d - j) * y ^ j)
  let sylv : Matrix (Fin (2 * d)) (Fin (2 * d)) ℤ := fun r c =>
    if r.val < d then
      if r.val ≤ c.val ∧ c.val ≤ r.val + d then a (c.val - r.val) else 0
    else
      if r.val - d ≤ c.val ∧ c.val ≤ r.val - d + d then b (c.val - (r.val - d)) else 0
  let res : ℤ := Matrix.det sylv
  res ≠ 0 → Int.gcd u v = 1 →
  let M : ℕ := (Finset.range (d + 1)).sup (fun j => max (a j).natAbs (b j).natAbs)
  let H_ab : ℝ := 1 + Real.log (M : ℝ)
  let R_d : ℝ := 2 * (d : ℝ) + Real.log (Nat.factorial (2 * d) : ℝ)
  let g : ℕ := Int.gcd (F0 u v) (F1 u v)
  let h_in : ℝ := Real.log ((max u.natAbs v.natAbs : ℕ) : ℝ)
  let h_out : ℝ := Real.log ((max ((F0 u v).natAbs / g) ((F1 u v).natAbs / g) : ℕ) : ℝ)
  g ∣ res.natAbs ∧
  |h_out - (d : ℝ) * h_in| ≤ R_d * H_ab ∧
  (res.natAbs.primeFactors).sum (fun p => Real.log (p : ℝ)) ≤ R_d * H_ab) ∧
(∀ (ι α : Type) (deg : ι → ℕ) (H : ι → ℝ) (bad : ι → Finset α → ℝ)
   (h canonical : ι → α → ℝ) (f : ι → α → α),
  (∀ i : ι, 2 ≤ deg i →
    let d : ℕ := deg i
    let R : ℝ := 2 * (d : ℝ) + Real.log (Nat.factorial (2 * d) : ℝ)
    1 ≤ H i ∧
    (∀ x : α, |h i (f i x) - (d : ℝ) * h i x| ≤ R * H i) ∧
    (∀ x : α, Filter.Tendsto (fun n : ℕ => h i (((f i)^[n]) x) / ((d : ℝ) ^ n))
      Filter.atTop (nhds (canonical i x))) ∧
    (∀ T : Finset α, bad i T ≤ 2 * (d : ℝ) * (H i - 1) + Real.log (Nat.factorial (2 * d) : ℝ))) →
  ∀ d : ℕ, 2 ≤ d →
    let R : ℝ := 2 * (d : ℝ) + Real.log (Nat.factorial (2 * d) : ℝ)
    let A : ℝ := R / ((d : ℝ) - 1)
    0 < A ∧ 0 < R ∧ ∀ i : ι, deg i = d →
      (∀ P : α, |h i P - canonical i P| ≤ A * H i) ∧
      (∀ T : Finset α, bad i T ≤ R * H i))) := by
  refine ⟨?_, ?_⟩
  · intro d a b u v hd F0 F1 sylv res hres hg M H_ab R_d g h_in h_out
    exact Er6Aux.part1 d a b u v hd sylv rfl (F0 u v) (F1 u v) rfl rfl hres hg M rfl
  · intro ι α deg H bad h canonical f hyp d hd
    dsimp only
    have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
    have hfR : (1 : ℝ) ≤ ((2 * d).factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (2 * d))
    have L0 : 0 ≤ Real.log ((2 * d).factorial : ℝ) := Real.log_nonneg hfR
    have hRpos : 0 < 2 * (d : ℝ) + Real.log ((2 * d).factorial : ℝ) := by linarith
    refine ⟨div_pos hRpos (by linarith), hRpos, ?_⟩
    intro i hi
    subst hi
    obtain ⟨hH, hstep, hlim, hbad⟩ := hyp i hd
    refine ⟨fun P => Er6Aux.part2 α (deg i) hd (H i) _ (h i) (canonical i) (f i)
      (mul_nonneg hRpos.le (by linarith)) hstep hlim P, fun T => ?_⟩
    have hb := hbad T
    have hprod := mul_nonneg L0 (sub_nonneg.mpr hH)
    nlinarith
