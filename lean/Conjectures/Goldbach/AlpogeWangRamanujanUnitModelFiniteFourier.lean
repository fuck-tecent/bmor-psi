import Mathlib

namespace Conjectures.Goldbach.AlpogeWangRamanujanUnitModelFiniteFourierAux

noncomputable def E (t : ℝ) : ℂ := Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)

theorem E_int (j : ℤ) : E (j : ℝ) = 1 := by
  unfold E
  rw [Complex.exp_eq_one_iff]
  exact ⟨j, by push_cast; ring⟩

theorem E_nat_mul (k : ℕ) (t : ℝ) : E ((k : ℝ) * t) = E t ^ k := by
  unfold E
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem geom (m : ℕ) (hm : 0 < m) (n : ℤ) :
    ∑ k ∈ Finset.range m, E ((k : ℝ) * ((n : ℝ) / (m : ℝ))) =
      if (m : ℤ) ∣ n then (m : ℂ) else 0 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  simp only [E_nat_mul]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    have h1 : E ((((m : ℤ) * j : ℤ) : ℝ) / (m : ℝ)) = 1 := by
      have h2 : ((((m : ℤ) * j : ℤ) : ℝ)) / (m : ℝ) = (j : ℝ) := by
        push_cast
        field_simp
      rw [h2]
      exact E_int j
    push_cast at h1 ⊢
    simp [h1]
  · have hne : E ((n : ℝ) / (m : ℝ)) ≠ 1 := by
      intro h1
      unfold E at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨j, hj⟩ := h1
      apply h
      have h2 : ((2 * Real.pi * ((n : ℝ) / (m : ℝ)) : ℝ) : ℂ) = (((j : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        rw [hj]
        push_cast
        ring
      have h3 : 2 * Real.pi * ((n : ℝ) / (m : ℝ)) = (j : ℝ) * (2 * Real.pi) := by
        exact_mod_cast h2
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      have h4 : (n : ℝ) / (m : ℝ) = (j : ℝ) := by
        apply mul_left_cancel₀ hpi
        linarith
      have h5 : (n : ℝ) = (m : ℝ) * (j : ℝ) := by
        rw [← h4]
        field_simp
      exact ⟨j, by exact_mod_cast h5⟩
    have hpow : E ((n : ℝ) / (m : ℝ)) ^ m = 1 := by
      rw [← E_nat_mul]
      have h2 : (m : ℝ) * ((n : ℝ) / (m : ℝ)) = (n : ℝ) := by field_simp
      rw [h2]
      exact E_int n
    rw [geom_sum_eq hne, hpow]
    simp

theorem mu_sum (N : ℕ) :
    ∑ m ∈ N.divisors, (ArithmeticFunction.moebius m : ℂ) = if N = 1 then 1 else 0 := by
  have h : ∑ m ∈ N.divisors, ArithmeticFunction.moebius m = if N = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  have h2 := congrArg (Int.cast : ℤ → ℂ) h
  push_cast at h2
  simpa using h2

theorem key (q : ℕ) (n : ℤ) (hq : 0 < q) :
    (∑ b ∈ Finset.range q,
      (∑ d ∈ (q.gcd (b : ℤ).natAbs).divisors,
        (d : ℂ) * (ArithmeticFunction.moebius (q/d) : ℂ)) *
        E ((b : ℝ)*(n : ℝ)/(q : ℝ))) =
      (q : ℂ) * (if n.natAbs.Coprime q then 1 else 0) := by
  have hq0 : q ≠ 0 := hq.ne'
  have hc : ∀ b : ℕ, (∑ d ∈ (q.gcd (b : ℤ).natAbs).divisors,
        (d : ℂ) * (ArithmeticFunction.moebius (q/d) : ℂ)) =
      ∑ d ∈ q.divisors,
        if d ∣ b then (d : ℂ) * (ArithmeticFunction.moebius (q/d) : ℂ) else 0 := by
    intro b
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Int.natAbs_natCast, Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, _⟩
      exact ⟨⟨h1, hq0⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨⟨h1, h2⟩, Nat.gcd_ne_zero_left hq0⟩
  simp only [hc, Finset.sum_mul]
  rw [Finset.sum_comm]
  have inner : ∀ d ∈ q.divisors,
      (∑ b ∈ Finset.range q,
        (if d ∣ b then (d : ℂ) * (ArithmeticFunction.moebius (q/d) : ℂ) else 0) *
          E ((b : ℝ)*(n : ℝ)/(q : ℝ))) =
      (q : ℂ) * (if ((q/d : ℕ) : ℤ) ∣ n then (ArithmeticFunction.moebius (q/d) : ℂ) else 0) := by
    intro d hd
    obtain ⟨hdq, _⟩ := Nat.mem_divisors.mp hd
    obtain ⟨m, rfl⟩ := hdq
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hq0)
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hq0)
    have hdiv : d * m / d = m := Nat.mul_div_cancel_left m hd0
    rw [hdiv]
    have hsum : (∑ b ∈ Finset.range (d*m),
          (if d ∣ b then (d : ℂ) * (ArithmeticFunction.moebius m : ℂ) else 0) *
            E ((b : ℝ)*(n : ℝ)/((d*m : ℕ) : ℝ))) =
        ∑ k ∈ Finset.range m, (d : ℂ) * (ArithmeticFunction.moebius m : ℂ) *
          E ((k : ℝ) * ((n : ℝ)/(m : ℝ))) := by
      simp only [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      have himg : (Finset.range (d*m)).filter (fun b => d ∣ b) =
          (Finset.range m).image (fun k => d * k) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hb, k, rfl⟩
          exact ⟨k, lt_of_mul_lt_mul_left hb (Nat.zero_le d), rfl⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨Nat.mul_lt_mul_of_pos_left hk hd0, dvd_mul_right d k⟩
      rw [himg, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hd0 h)]
      apply Finset.sum_congr rfl
      intro k _
      congr 2
      have hd' : (d : ℝ) ≠ 0 := by positivity
      have hm' : (m : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    rw [hsum, ← Finset.mul_sum, geom m hm0 n]
    push_cast
    split_ifs <;> ring
  rw [Finset.sum_congr rfl inner, ← Finset.mul_sum]
  congr 1
  rw [Nat.sum_div_divisors q
    (fun m => if ((m : ℕ) : ℤ) ∣ n then (ArithmeticFunction.moebius m : ℂ) else 0)]
  rw [← Finset.sum_filter]
  have hfilt : q.divisors.filter (fun m : ℕ => ((m : ℕ) : ℤ) ∣ n) =
      (Nat.gcd q n.natAbs).divisors := by
    ext m
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, Int.natCast_dvd]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨⟨h1, h2⟩, Nat.gcd_ne_zero_left hq0⟩
    · rintro ⟨⟨h1, h2⟩, _⟩
      exact ⟨⟨h1, hq0⟩, h2⟩
  rw [hfilt, mu_sum]
  have hiff : Nat.gcd q n.natAbs = 1 ↔ n.natAbs.Coprime q := by
    rw [Nat.gcd_comm]
  simp only [hiff]

theorem main (q : ℕ) (n : ℤ) (hq : 0 < q) :
    (if n.natAbs.Coprime q then (q : ℂ)/(q.totient : ℂ) else 0) =
      (∑ b ∈ Finset.range q,
        (∑ d ∈ (q.gcd (b : ℤ).natAbs).divisors,
          (d : ℂ) * (ArithmeticFunction.moebius (q/d) : ℂ)) *
        Complex.exp (((2*Real.pi*((b : ℝ)*(n : ℝ)/(q : ℝ)) : ℝ) : ℂ)*Complex.I))/(q.totient : ℂ) := by
  have h := key q n hq
  unfold E at h
  rw [h]
  split_ifs <;> simp

end Conjectures.Goldbach.AlpogeWangRamanujanUnitModelFiniteFourierAux

theorem Conjectures.Goldbach.AlpogeWangRamanujanUnitModelFiniteFourier : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let c := fun (q : ℕ) (n : ℤ) =>
      ∑ d ∈ (q.gcd n.natAbs).divisors, (d : ℂ) * (ArithmeticFunction.moebius (q/d) : ℂ)
    let g := fun (R n : ℕ) =>
      ∑ r ∈ Finset.Icc 1 R, (ArithmeticFunction.moebius r : ℂ) * c r (n : ℤ)/(r.totient : ℂ)
    let u := fun (q n : ℕ) =>
      if n.Coprime q then (q : ℂ)/(q.totient : ℂ) else 0
    ∀ (q : ℕ) (n : ℤ), 0 < q →
      (if n.natAbs.Coprime q then (q : ℂ)/(q.totient : ℂ) else 0) =
        (∑ b ∈ Finset.range q, c q (b : ℤ) *
          e ((b : ℝ)*(n : ℝ)/(q : ℝ)))/(q.totient : ℂ)) := by
  intro e c _ _ q n hq
  exact Conjectures.Goldbach.AlpogeWangRamanujanUnitModelFiniteFourierAux.main q n hq
