import Mathlib.Tactic

theorem Conjectures.Goldbach.Legendre1798ContinuedFractionConvergentCriterion : (letI := Classical.propDecidable;
∀ (α : ℝ) (p : ℤ) (q : ℕ), 1 ≤ q → Nat.gcd p.natAbs q = 1 →
  |α - (p : ℝ) / (q : ℝ)| < (1 : ℝ) / (2 * (q : ℝ) ^ 2) →
  ∀ (p' : ℤ) (q' : ℕ), 1 ≤ q' → q' < q →
    |(q : ℝ) * α - (p : ℝ)| < |(q' : ℝ) * α - (p' : ℝ)|) := by
  intro α p q hq hg hα p' q' hq' hlt
  have hqR : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hpR : (0:ℝ) < q' := by exact_mod_cast (by omega : 0 < q')
  have hltR : (q':ℝ) < q := by exact_mod_cast hlt
  let d : ℤ := p*q' - p'*q
  have hd : d ≠ 0 := by
    intro h
    have he : p*(q':ℤ) = p'*(q:ℤ) := sub_eq_zero.mp h
    have he' := congrArg Int.natAbs he
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at he'
    have hc : Nat.Coprime q p.natAbs := Nat.Coprime.symm hg
    have hdiv : q ∣ p.natAbs*q' := he' ▸ dvd_mul_left _ _
    exact (Nat.not_le_of_gt hlt) (Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_left hdiv))
  have hd1 : (1:ℝ) ≤ |(d:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |d| by have := abs_pos.mpr hd; omega)
  let e := (q:ℝ)*α-p
  let e' := (q':ℝ)*α-p'
  have he : 2*(q:ℝ)*|e| < 1 := by
    have h := (lt_div_iff₀ (show 0 < 2*(q:ℝ)^2 by positivity)).mp hα
    have hid : e = (α-(p:ℝ)/q)*q := by dsimp [e]; field_simp
    rw [hid,abs_mul,abs_of_pos hqR]
    nlinarith only [h]
  change |e| < |e'|
  by_contra! h
  have hid : (d:ℝ) = (q:ℝ)*e' - (q':ℝ)*e := by dsimp [d,e,e']; push_cast; ring
  have hh := abs_sub ((q:ℝ)*e') ((q':ℝ)*e)
  rw [← hid, abs_mul, abs_mul, abs_of_pos hqR, abs_of_pos hpR] at hh
  nlinarith only [hh, hd1, he, mul_le_mul_of_nonneg_left h hqR.le,
    mul_le_mul_of_nonneg_right hltR.le (abs_nonneg e)]
