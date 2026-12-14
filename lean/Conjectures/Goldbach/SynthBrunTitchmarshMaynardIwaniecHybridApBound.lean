import Mathlib
namespace BrunTitchmarshHybrid
lemma quotient_transfer (X P L D a : ℝ) (hX : 0 ≤ X) (hP : 0 < P)
    (hL : 0 < L) (hD : 0 < D) (hc : a*L ≤ (5/2:ℝ)*D) :
    a*X/(P*D) ≤ (5/2:ℝ)*X/(P*L) := by
  apply (div_le_div_iff₀ (mul_pos hP hD) (mul_pos hP hL)).mpr
  have h := mul_le_mul_of_nonneg_left hc (mul_nonneg hX hP.le)
  convert h using 1 <;> ring
end BrunTitchmarshHybrid

theorem Conjectures.Goldbach.SynthBrunTitchmarshMaynardIwaniecHybridApBound : (letI := Classical.propDecidable;
∀ (x q a : ℕ),
  16 ≤ x → 1 ≤ q → (q : ℝ) ≤ (x : ℝ) ^ ((9 : ℝ) / 20) → Nat.Coprime a q →
  let pi_ap : ℝ := (((Finset.Icc 1 x).filter (fun p : ℕ => Nat.Prime p ∧ p % q = a % q)).card : ℝ);
  ((q : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 8) →
    pi_ap ≤ 2 * (x : ℝ) / ((Nat.totient q : ℝ) * Real.log ((x : ℝ) / (q : ℝ)))) →
  ((x : ℝ) ^ ((1 : ℝ) / 8) < (q : ℝ) →
    pi_ap ≤ ((41 : ℝ) / 20) * (x : ℝ) /
      ((Nat.totient q : ℝ) * Real.log ((x : ℝ) / ((q : ℝ) ^ ((3 : ℝ) / 8))))) →
  pi_ap ≤ ((5 : ℝ) / 2) * (x : ℝ) / ((Nat.totient q : ℝ) * Real.log (x : ℝ))) := by
  classical
  intro x q a hx hq hqhi hcop
  dsimp only
  intro hm hi
  have hx0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hphi : (0:ℝ) < Nat.totient q := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  have hl : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  by_cases hs : (q:ℝ) ≤ (x:ℝ)^((1:ℝ)/8)
  · apply (hm hs).trans
    have hlog : Real.log (q:ℝ) ≤ ((1:ℝ)/8)*Real.log (x:ℝ) := by
      have h := Real.log_le_log hq0 hs
      rwa [Real.log_rpow hx0] at h
    have hd : (7/8:ℝ)*Real.log (x:ℝ) ≤ Real.log ((x:ℝ)/(q:ℝ)) := by
      rw [Real.log_div hx0.ne' hq0.ne']
      linarith
    apply BrunTitchmarshHybrid.quotient_transfer (x:ℝ) (Nat.totient q:ℝ)
      (Real.log (x:ℝ)) (Real.log ((x:ℝ)/(q:ℝ))) 2 hx0.le hphi hl (by linarith)
    linarith
  · apply (hi (lt_of_not_ge hs)).trans
    have hlog : Real.log (q:ℝ) ≤ ((9:ℝ)/20)*Real.log (x:ℝ) := by
      have h := Real.log_le_log hq0 hqhi
      rwa [Real.log_rpow hx0] at h
    have hd : (133/160:ℝ)*Real.log (x:ℝ) ≤
        Real.log ((x:ℝ)/((q:ℝ)^((3:ℝ)/8))) := by
      rw [Real.log_div hx0.ne' (Real.rpow_pos_of_pos hq0 _).ne',Real.log_rpow hq0]
      linarith
    apply BrunTitchmarshHybrid.quotient_transfer (x:ℝ) (Nat.totient q:ℝ)
      (Real.log (x:ℝ)) (Real.log ((x:ℝ)/((q:ℝ)^((3:ℝ)/8)))) (41/20) hx0.le hphi hl (by linarith)
    linarith

