import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open ArithmeticFunction

private theorem mangoldtReciprocalBound (n : ℕ) (hn : 0 < n) :
    (∑ m ∈ Finset.Icc 1 n, vonMangoldt m / (m : ℝ)) ≤ 2 * Real.log n := by
  classical
  let A := Finset.Icc 1 n
  let D := fun m k : ℕ => if m ∣ k then vonMangoldt m else (0 : ℝ)
  have hcount (m : ℕ) :
      (∑ k ∈ A, D m k) = vonMangoldt m * ((n / m : ℕ) : ℝ) := by
    have hA : A = Finset.Ioc 0 n := by
      ext k
      simp [A, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
    rw [show (∑ k ∈ A, D m k) =
      ∑ k ∈ A.filter (fun k => m ∣ k), vonMangoldt m by simp only [Finset.sum_filter, D]]
    rw [hA, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]
  have hdivisors (k : ℕ) (hk : k ∈ A) :
      (∑ m ∈ A, D m k) = Real.log k := by
    have hk' := Finset.mem_Icc.mp hk
    have h0 : 0 < k := hk'.1
    have hS : A.filter (fun m => m ∣ k) = k.divisors := by
      ext m
      rw [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · exact fun h => ⟨h.2, h0.ne'⟩
      · intro h
        exact ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h.1 h0,
          (Nat.le_of_dvd h0 h.1).trans hk'.2⟩, h.1⟩
    rw [show (∑ m ∈ A, D m k) =
      ∑ m ∈ A.filter (fun m => m ∣ k), vonMangoldt m by simp only [Finset.sum_filter, D],
      hS, vonMangoldt_sum]
  have hswap : (∑ m ∈ A, vonMangoldt m * ((n / m : ℕ) : ℝ)) =
      ∑ k ∈ A, Real.log k := by
    simp only [← hcount]
    calc
      (∑ m ∈ A, ∑ k ∈ A, D m k) = ∑ k ∈ A, ∑ m ∈ A, D m k := Finset.sum_comm
      _ = ∑ k ∈ A, Real.log k := Finset.sum_congr rfl hdivisors
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : (∑ k ∈ A, Real.log k) ≤ (n : ℝ) * Real.log n := by
    calc
      (∑ k ∈ A, Real.log k) ≤ ∑ k ∈ A, Real.log n := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hz := Finset.mem_Icc.mp hk
        exact Real.log_le_log (by exact_mod_cast hz.1) (by exact_mod_cast hz.2)
      _ = (n : ℝ) * Real.log n := by simp [A, nsmul_eq_mul, Nat.card_Icc]
  have hterm (m : ℕ) (hm : m ∈ A) :
      (n : ℝ) * (vonMangoldt m / (m : ℝ)) ≤
        2 * (vonMangoldt m * ((n / m : ℕ) : ℝ)) := by
    have h := Finset.mem_Icc.mp hm
    have hmR : (0 : ℝ) < m := by exact_mod_cast h.1
    have h1 : 1 ≤ n / m := by
      apply (Nat.le_div_iff_mul_le h.1).2
      simpa using h.2
    have hf : (n : ℝ) / m ≤ 2 * ((n / m : ℕ) : ℝ) := by
      apply (div_le_iff₀ hmR).2
      have hcast : ((n / m : ℕ) : ℝ) * m + ((n % m : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast (show n / m * m + n % m = n by simpa [Nat.mul_comm] using Nat.div_add_mod n m)
      have hrem : ((n % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt n h.1
      have h1R : (1 : ℝ) ≤ ((n / m : ℕ) : ℝ) := by exact_mod_cast h1
      have hmul := mul_le_mul_of_nonneg_right h1R hmR.le
      nlinarith only [hcast, hrem, hmul]
    have hh := mul_le_mul_of_nonneg_left hf (vonMangoldt_nonneg (n := m))
    linarith only [show (n : ℝ) * (vonMangoldt m / m) = vonMangoldt m * (n / m) by ring,
      show vonMangoldt m * (2 * ((n / m : ℕ) : ℝ)) = 2 * (vonMangoldt m * ((n / m : ℕ) : ℝ)) by ring, hh]
  apply (mul_le_mul_iff_of_pos_left hnR).mp
  calc
    (n : ℝ) * (∑ m ∈ A, vonMangoldt m / (m : ℝ)) ≤
        ∑ m ∈ A, 2 * (vonMangoldt m * ((n / m : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    _ = 2 * (∑ k ∈ A, Real.log k) := by rw [← Finset.mul_sum, hswap]
    _ ≤ 2 * ((n : ℝ) * Real.log n) := mul_le_mul_of_nonneg_left hlog (by norm_num)
    _ = (n : ℝ) * (2 * Real.log n) := by ring

theorem Conjectures.Legendre.RedAThetaAuxiliaryThreeEighths : (by
  classical
  exact
    let beta (q d m : ℕ) : ℝ :=
      if m % q = 1 then
        ArithmeticFunction.vonMangoldt m *
          (if d ∣ m then 1 else if ∃ j ∈ Finset.range d, j ^ 2 % d = m % d then 0 else 2)
      else 0
    let H (x : ℝ) (m : ℕ) : ℝ := max 0 ((m : ℝ)⁻¹ - x⁻¹)
    ∀ w : ℕ → ℝ, (∀ m, 0 ≤ w m ∧ w m ≤ 2) →
      ∀ d : ℕ, d.Prime → d % 18480 = 9239 →
        ∀ x : ℝ, 2 ≤ x → Real.rpow x (3/8 : ℝ) * Real.sqrt (Real.log (2*x)) ≤ (d : ℝ) →
          |∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (w m - 1) * beta 18480 d m * H x m| ≤
            4 * (d : ℝ)^2 / x ^ (3 / 4 : ℝ)) := by
  classical
  intro beta H w hw d _ _ x hx hxd
  have hx0 : 0 < x := by linarith
  let n := ⌊x⌋₊
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_floor hx)
  have hnle : (n : ℝ) ≤ x := Nat.floor_le hx0.le
  have hterm (m : ℕ) (hm : m ∈ Finset.Icc 1 n) :
      |(w m - 1) * beta 18480 d m * H x m| ≤ 2 * (vonMangoldt m / (m : ℝ)) := by
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hLam : 0 ≤ vonMangoldt m := vonMangoldt_nonneg
    have hw1 : |w m - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hw m).1], by linarith [(hw m).2]⟩
    have hH : |H x m| ≤ (m : ℝ)⁻¹ := by
      change |max 0 ((m : ℝ)⁻¹ - x⁻¹)| ≤ _
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le (inv_nonneg.mpr hm0.le) (sub_le_self _ (inv_nonneg.mpr hx0.le))
    have hbeta : |beta 18480 d m| ≤ 2 * vonMangoldt m := by
      dsimp only [beta]
      split_ifs <;> simp [abs_of_nonneg hLam, abs_mul] <;> linarith
    rw [abs_mul, abs_mul]
    calc
      |w m - 1| * |beta 18480 d m| * |H x m|
          ≤ (1 * (2 * vonMangoldt m)) * (m : ℝ)⁻¹ := by
        exact mul_le_mul (mul_le_mul hw1 hbeta (abs_nonneg _) (by norm_num))
          hH (abs_nonneg _) (by positivity)
      _ = 2 * (vonMangoldt m / (m : ℝ)) := by ring
  have htop : |∑ m ∈ Finset.Icc 1 n, (w m - 1) * beta 18480 d m * H x m| ≤
      4 * Real.log x := by
    calc
      _ ≤ ∑ m ∈ Finset.Icc 1 n, 2 * (vonMangoldt m / (m : ℝ)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
      _ = 2 * (∑ m ∈ Finset.Icc 1 n, vonMangoldt m / (m : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ 2 * (2 * Real.log n) := mul_le_mul_of_nonneg_left (mangoldtReciprocalBound n hn) (by norm_num)
      _ ≤ 4 * Real.log x := by
        have h := Real.log_le_log (Nat.cast_pos.mpr hn) hnle
        linarith
  refine htop.trans ?_
  have hxpow : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hlog : Real.log x ≤ Real.log (2 * x) := Real.log_le_log hx0 (by linarith)
  have hlog0 : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hsquare : (x ^ (3 / 8 : ℝ)) ^ 2 = x ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hd : x ^ (3 / 4 : ℝ) * Real.log (2*x) ≤ (d : ℝ)^2 := by
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ x ^ (3 / 8 : ℝ) * Real.sqrt (Real.log (2*x))) hxd 2
    rwa [mul_pow, Real.sq_sqrt hlog0, hsquare] at hs
  apply (le_div_iff₀ hxpow).2
  have hb := mul_le_mul_of_nonneg_left hlog hxpow.le
  linarith only [show 4 * Real.log x * x ^ (3 / 4 : ℝ) = 4 * (x ^ (3 / 4 : ℝ) * Real.log x) by ring,
    hb, hd]
