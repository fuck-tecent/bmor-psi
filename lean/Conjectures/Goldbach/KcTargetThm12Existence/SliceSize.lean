import Mathlib

-- From SliceSize.
section

namespace KcChangedInterval

/-- Height bounds (C.31) with the constants from the available C.30 proof. -/
theorem approximation_heights {Y α e q c b ep s x j u : ℝ}
    (hY : 0 < Y) (he : 0 < e) (hq : 0 < q)
    (hqhi : q ≤ 2 * Y ^ (51 / 100 : ℝ))
    (happrox : |q * α - c| ≤ 3 * Y ^ (-49 / 100 : ℝ))
    (hτv : |x + (b - ep * s) * α| ≤ 16)
    (hτz : |j + u * (α / e)| ≤ 16)
    (hbe : |b - ep * s| ≤ 3 * Y)
    (hu : |u| ≤ 144 * e * Y) :
    |q * x + c * (b - ep * s)| ≤ 44 * Y ^ (51 / 100 : ℝ) ∧
      |q * e * j + c * u| ≤ 464 * e * Y ^ (51 / 100 : ℝ) := by
  have hξ : q * x + c * (b - ep * s) =
      q * (x + (b - ep * s) * α) - (q * α - c) * (b - ep * s) := by ring
  have hυ : q * e * j + c * u = q * e * (j + u * (α / e)) - (q * α - c) * u := by
    field_simp
    ring
  have hsub (a b : ℝ) : |a - b| ≤ |a| + |b| := by
    simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
  have hpow : Y ^ (-49 / 100 : ℝ) * Y = Y ^ (51 / 100 : ℝ) := by
    calc
      _ = Y ^ (-49 / 100 : ℝ) * Y ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hY]; congr 1; norm_num
  constructor
  · rw [hξ]
    calc
      _ ≤ |q * (x + (b - ep * s) * α)| + |(q * α - c) * (b - ep * s)| := hsub _ _
      _ ≤ 2 * Y ^ (51 / 100 : ℝ) * 16 + (3 * Y ^ (-49 / 100 : ℝ)) * (3 * Y) := by
        rw [abs_mul, abs_of_pos hq, abs_mul]
        exact add_le_add (mul_le_mul hqhi hτv (abs_nonneg _) (by positivity))
          (mul_le_mul happrox hbe (abs_nonneg _) (by positivity))
      _ = 41 * Y ^ (51 / 100 : ℝ) := by
        rw [show (3 * Y ^ (-49 / 100 : ℝ)) * (3 * Y) = 9 * (Y ^ (-49 / 100 : ℝ) * Y) by ring, hpow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · rw [hυ]
    calc
      _ ≤ |q * e * (j + u * (α / e))| + |(q * α - c) * u| := hsub _ _
      _ ≤ (2 * Y ^ (51 / 100 : ℝ)) * e * 16 +
          (3 * Y ^ (-49 / 100 : ℝ)) * (144 * e * Y) := by
        rw [abs_mul, abs_of_pos (mul_pos hq he), abs_mul]
        exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right hqhi he.le) hτz
          (abs_nonneg _) (by positivity)) (mul_le_mul happrox hu (abs_nonneg _) (by positivity))
      _ = _ := by
        rw [show (3 * Y ^ (-49 / 100 : ℝ)) * (144 * e * Y) =
          432 * e * (Y ^ (-49 / 100 : ℝ) * Y) by ring, hpow]
        ring

/-- All three scale comparisons needed by the rectangle and exceptional counts. -/
theorem comparison_widths {Y e pe p Q : ℝ}
    (hY : 1 ≤ Y) (hlarge : 4096 ≤ Y ^ (1 / 80 : ℝ))
    (he : 0 < e) (hee : e ≤ 4 * Y)
    (hpe : Y ^ (3 / 4 : ℝ) < pe) (hp : Y ^ (3 / 4 : ℝ) < p)
    (hQ : Q = e * p) (hQhi : Q ≤ 16 * Y ^ (2 : ℝ)) :
    88 * Y ^ (51 / 100 : ℝ) < Y ^ (3 / 4 : ℝ) ∧
      Q ^ (1 / 250 : ℝ) < pe ∧ 928 * e * Y ^ (51 / 100 : ℝ) ≤ Q ^ (87 / 100 : ℝ) := by
  have hY' : 0 < Y := zero_lt_one.trans_le hY
  have hp' : 0 < p := (Real.rpow_pos_of_pos hY' _).trans hp
  have hpow (a : ℝ) (ha : 1 / 80 ≤ a) : 4096 ≤ Y ^ a :=
    hlarge.trans (Real.rpow_le_rpow_of_exponent_le hY ha)
  refine ⟨?_, ?_, ?_⟩
  · have hg : (88 : ℝ) < Y ^ (24 / 100 : ℝ) := (by norm_num : (88 : ℝ) < 4096).trans_le
      (hpow _ (by norm_num))
    calc
      _ < Y ^ (24 / 100 : ℝ) * Y ^ (51 / 100 : ℝ) := mul_lt_mul_of_pos_right hg (by positivity)
      _ = _ := by rw [← Real.rpow_add hY']; congr 1; norm_num
  · have hg : (16 : ℝ) < Y ^ (371 / 500 : ℝ) := (by norm_num : (16 : ℝ) < 4096).trans_le
      (hpow _ (by norm_num))
    have h16 : (16 : ℝ) ^ (1 / 250 : ℝ) ≤ 16 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16)
        (by norm_num : (1 / 250 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 16)
    calc
      _ ≤ (16 * Y ^ (2 : ℝ)) ^ (1 / 250 : ℝ) :=
        Real.rpow_le_rpow (by rw [hQ]; positivity) hQhi (by norm_num)
      _ = (16 : ℝ) ^ (1 / 250 : ℝ) * Y ^ (1 / 125 : ℝ) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (by positivity), ← Real.rpow_mul hY'.le]
        congr 1
        norm_num
      _ ≤ 16 * Y ^ (1 / 125 : ℝ) := mul_le_mul_of_nonneg_right h16 (by positivity)
      _ < Y ^ (371 / 500 : ℝ) * Y ^ (1 / 125 : ℝ) := mul_lt_mul_of_pos_right hg (by positivity)
      _ = Y ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hY']; congr 1; norm_num
      _ < pe := hpe
  · have h4 : (4 : ℝ) ^ (13 / 100 : ℝ) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
        (by norm_num : (13 / 100 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 4)
    have h13 : e ^ (13 / 100 : ℝ) ≤ 4 * Y ^ (13 / 100 : ℝ) := by
      calc
        _ ≤ (4 * Y) ^ (13 / 100 : ℝ) := Real.rpow_le_rpow he.le hee (by norm_num)
        _ = (4 : ℝ) ^ (13 / 100 : ℝ) * Y ^ (13 / 100 : ℝ) := Real.mul_rpow (by norm_num) hY'.le
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
    have h87 : Y ^ (261 / 400 : ℝ) ≤ p ^ (87 / 100 : ℝ) := by
      calc
        _ = (Y ^ (3 / 4 : ℝ)) ^ (87 / 100 : ℝ) := by rw [← Real.rpow_mul hY'.le]; congr 1; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hp.le (by norm_num)
    have hgap : 3712 * Y ^ (64 / 100 : ℝ) ≤ Y ^ (261 / 400 : ℝ) := by
      calc
        _ ≤ Y ^ (1 / 80 : ℝ) * Y ^ (64 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right ((by norm_num : (3712 : ℝ) ≤ 4096).trans hlarge) (by positivity)
        _ = _ := by rw [← Real.rpow_add hY']; congr 1; norm_num
    calc
      _ = 928 * (e ^ (87 / 100 : ℝ) * e ^ (13 / 100 : ℝ)) * Y ^ (51 / 100 : ℝ) := by
        rw [← Real.rpow_add he, show (87 / 100 + 13 / 100 : ℝ) = 1 by norm_num, Real.rpow_one]
      _ ≤ 928 * (e ^ (87 / 100 : ℝ) * (4 * Y ^ (13 / 100 : ℝ))) * Y ^ (51 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h13 (by positivity)) (by norm_num)) (by positivity)
      _ = e ^ (87 / 100 : ℝ) * (3712 * Y ^ (64 / 100 : ℝ)) := by
        rw [show 928 * (e ^ (87 / 100 : ℝ) * (4 * Y ^ (13 / 100 : ℝ))) * Y ^ (51 / 100 : ℝ) =
          e ^ (87 / 100 : ℝ) * (3712 * (Y ^ (13 / 100 : ℝ) * Y ^ (51 / 100 : ℝ))) by ring,
          ← Real.rpow_add hY']
        congr 2
        norm_num
      _ ≤ e ^ (87 / 100 : ℝ) * p ^ (87 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_left (hgap.trans h87) (by positivity)
      _ = _ := by rw [hQ, Real.mul_rpow he.le hp'.le]

end KcChangedInterval

end

-- From StrongApproximation.
section

namespace KCSevenMinor

private theorem primitive_dirichlet (α : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ q c : ℤ, 0 < q ∧ q ≤ (n : ℤ) ∧ Int.gcd q c = 1 ∧
      |(q : ℝ) * α - (c : ℝ)| ≤ 1 / ((n : ℝ) + 1) := by
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α hn
  have hdenpos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
  refine ⟨(r.den : ℤ), r.num, by exact_mod_cast r.pos, by exact_mod_cast hden, ?_, ?_⟩
  · change (Int.natAbs (r.den : ℤ)).gcd r.num.natAbs = 1
    rw [Int.natAbs_natCast, Nat.gcd_comm]
    exact r.reduced
  · push_cast
    rw [Rat.cast_def, ← div_div, le_div_iff₀ hdenpos] at hr
    have hmul : (r.den : ℝ) * (α - (r.num : ℝ) / r.den) =
        (r.den : ℝ) * α - (r.num : ℝ) := by
      field_simp
    rw [← hmul, abs_mul, abs_of_pos hdenpos, mul_comm]
    exact hr

/-- Complete a primitive approximation to a basis with a nonnegative second denominator. -/
private theorem bezout_complement {q c : ℤ} (hq : 0 < q) (hc : Int.gcd q c = 1) :
    ∃ u v : ℤ, 0 ≤ u ∧ u < q ∧ c * u - q * v = 1 := by
  let a := Int.gcdA q c
  let b := Int.gcdB q c
  let u := b % q
  let v := -a - c * (b / q)
  have hbez : q * a + c * b = 1 := by
    have he := Int.gcd_eq_gcd_ab q c
    rw [hc] at he
    exact he.symm
  have hemod : u + b / q * q = b := Int.emod_add_ediv_mul b q
  refine ⟨u, v, Int.emod_nonneg b hq.ne', Int.emod_lt_of_pos b hq, ?_⟩
  dsimp only [v]
  linear_combination hbez + c * hemod

/-- The approximation of Karalis and Cleveland, (C.30), with a Bézout completion. -/
theorem strong_rational_approximation (Y α : ℝ) (hY : 1 ≤ Y) (p : ℤ) (hp : 1 < p)
    (hstrong : ∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ Y ^ (49 / 100 : ℝ) →
      Y ^ (-51 / 100 : ℝ) < |(q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)|) :
    ∃ q c : ℤ, 0 < q ∧ Int.gcd q c = 1 ∧ ¬ p ∣ c ∧
      Y ^ (49 / 100 : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ 2 * Y ^ (51 / 100 : ℝ) ∧
      |(q : ℝ) * α - (c : ℝ)| ≤ 3 * Y ^ (-49 / 100 : ℝ) := by
  have hYpos : 0 < Y := by linarith
  let n := ⌊Y ^ (51 / 100 : ℝ)⌋₊
  have hn : 0 < n := Nat.le_floor (by
    norm_num
    exact Real.one_le_rpow hY (by norm_num))
  obtain ⟨q, c, hq, hqmax, hc, hqc⟩ := primitive_dirichlet α hn
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hqupper : (q : ℝ) ≤ Y ^ (51 / 100 : ℝ) := by
    exact (show (q : ℝ) ≤ (n : ℝ) by exact_mod_cast hqmax).trans (Nat.floor_le (by positivity))
  have hqc' : |(q : ℝ) * α - (c : ℝ)| < Y ^ (-51 / 100 : ℝ) := by
    refine hqc.trans_lt ?_
    have hfloor := Nat.lt_floor_add_one (Y ^ (51 / 100 : ℝ))
    rw [show (-51 / 100 : ℝ) = -(51 / 100 : ℝ) by ring, Real.rpow_neg hYpos.le, ← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) hfloor
  have hqlower : Y ^ (49 / 100 : ℝ) < (q : ℝ) := by
    by_contra! hle
    have htest := (hstrong q (by omega) hle).trans_le (round_le ((q : ℝ) * α) c)
    exact (not_lt_of_ge htest.le) hqc'
  have hε : Y ^ (-51 / 100 : ℝ) ≤ Y ^ (-49 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have hqc'' := hqc'.le.trans hε
  by_cases hpc : p ∣ c
  · obtain ⟨u, v, hu, huq, hdet⟩ := bezout_complement hq hc
    have huR : 0 ≤ (u : ℝ) := by exact_mod_cast hu
    have huqR : (u : ℝ) ≤ q := by exact_mod_cast huq.le
    have hcoprime : Int.gcd (q + u) (c + v) = 1 := by
      have hdiv := dvd_sub
        (dvd_mul_of_dvd_left (Int.gcd_dvd_left (q + u) (c + v)) c)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right (q + u) (c + v)) q)
      have he : (q + u) * c - q * (c + v) = 1 := by linear_combination hdet
      rw [he] at hdiv
      obtain ⟨a, ha⟩ := hdiv
      exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg _) ha.symm
    have hpcv : ¬p ∣ c + v := by
      intro h
      have hpv : p ∣ v := by simpa only [add_sub_cancel_left] using dvd_sub h hpc
      have hd := dvd_sub (dvd_mul_of_dvd_left hpc u) (dvd_mul_of_dvd_right hpv q)
      rw [hdet] at hd
      obtain ⟨a, ha⟩ := hd
      have hpone := Int.eq_one_of_mul_eq_one_right (by omega : 0 ≤ p) ha.symm
      omega
    have hdetR : (c : ℝ) * (u : ℝ) - (q : ℝ) * (v : ℝ) = 1 := by exact_mod_cast hdet
    have hrel : (q : ℝ) * ((u : ℝ) * α - (v : ℝ)) =
        1 + (u : ℝ) * ((q : ℝ) * α - (c : ℝ)) := by linear_combination hdetR
    have huv : (q : ℝ) * |(u : ℝ) * α - (v : ℝ)| ≤
        1 + (u : ℝ) * |(q : ℝ) * α - (c : ℝ)| := by
      calc
        _ = |(q : ℝ) * ((u : ℝ) * α - (v : ℝ))| := by rw [abs_mul, abs_of_pos hqpos]
        _ ≤ _ := by
          rw [hrel]
          have h := abs_add_le (1 : ℝ) ((u : ℝ) * ((q : ℝ) * α - (c : ℝ)))
          simpa only [abs_one, abs_mul, abs_of_nonneg huR] using h
    have hqinverse : 1 ≤ (q : ℝ) * Y ^ (-49 / 100 : ℝ) := by
      calc
        (1 : ℝ) = Y ^ (49 / 100 : ℝ) * Y ^ (-49 / 100 : ℝ) := by
          rw [← Real.rpow_add hYpos]
          norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right hqlower.le (by positivity)
    have husmall : |(u : ℝ) * α - (v : ℝ)| ≤ 2 * Y ^ (-49 / 100 : ℝ) := by
      apply le_of_mul_le_mul_left _ hqpos
      have hterm := mul_le_mul huqR hqc'' (abs_nonneg _) hqpos.le
      nlinarith only [huv, hterm, hqinverse]
    refine ⟨q + u, c + v, by omega, hcoprime, hpcv, ?_, ?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith
    · push_cast
      have he : ((q : ℝ) + (u : ℝ)) * α - ((c : ℝ) + (v : ℝ)) =
          ((q : ℝ) * α - (c : ℝ)) + ((u : ℝ) * α - (v : ℝ)) := by ring
      rw [he]
      exact (abs_add_le _ _).trans (by linarith [hqc'', husmall])
  · exact ⟨q, c, hq, hc, hpc, hqlower, by linarith,
      by linarith [Real.rpow_nonneg hYpos.le (-49 / 100 : ℝ)]⟩

end KCSevenMinor

end
