import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthB47FareyMajorArcDisjointnessAndMeasure : (letI := Classical.propDecidable;
∀ (Q : ℕ) (delta : ℝ),
  1 ≤ Q → 0 < delta →
  (∀ (a1 a2 : ℤ) (q1 q2 : ℕ), 1 ≤ q1 → q1 ≤ Q → 1 ≤ q2 → q2 ≤ Q →
    ((a1 : ℝ) / (q1 : ℝ) ≠ (a2 : ℝ) / (q2 : ℝ)) →
    (1 : ℝ) / ((Q : ℝ) ^ 2) ≤ |(a1 : ℝ) / (q1 : ℝ) - (a2 : ℝ) / (q2 : ℝ)|) ∧
  (2 * delta * (Q : ℝ) ^ 2 < 1 →
    ∀ (a1 a2 : ℤ) (q1 q2 : ℕ) (alpha : ℝ), 1 ≤ q1 → q1 ≤ Q → 1 ≤ q2 → q2 ≤ Q →
      ((a1 : ℝ) / (q1 : ℝ) ≠ (a2 : ℝ) / (q2 : ℝ)) →
      ¬ (|alpha - (a1 : ℝ) / (q1 : ℝ)| < delta ∧ |alpha - (a2 : ℝ) / (q2 : ℝ)| < delta)) ∧
  (Finset.sum (Finset.Icc 1 Q) (fun q => (Nat.totient q : ℝ) * (2 * delta)) ≤ 2 * delta * (Q : ℝ) ^ 2)) := by
  classical
  intro Q delta hQ hd
  have hQr : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have D (a1 a2 : ℤ) (q1 q2 : ℕ) (h1 : 1 ≤ q1) (h1Q : q1 ≤ Q)
      (h2 : 1 ≤ q2) (h2Q : q2 ≤ Q)
      (hne : (a1:ℝ)/(q1:ℝ) ≠ (a2:ℝ)/(q2:ℝ)) :
      (1:ℝ)/(Q:ℝ)^2 ≤ |(a1:ℝ)/(q1:ℝ) - (a2:ℝ)/(q2:ℝ)| := by
    have hq1 : (0:ℝ) < q1 := by exact_mod_cast (show 0 < q1 by omega)
    have hq2 : (0:ℝ) < q2 := by exact_mod_cast (show 0 < q2 by omega)
    have hle1 : (q1:ℝ) ≤ Q := by exact_mod_cast h1Q
    have hle2 : (q2:ℝ) ≤ Q := by exact_mod_cast h2Q
    have hn : (a1 * (q2:ℤ) - a2 * (q1:ℤ)) ≠ 0 := by
      intro hz
      apply hne
      apply (div_eq_div_iff hq1.ne' hq2.ne').2
      exact_mod_cast sub_eq_zero.mp hz
    have hab : (1:ℤ) ≤ |a1 * (q2:ℤ) - a2 * (q1:ℤ)| := by
      have ht := abs_pos.mpr hn
      omega
    have hR : (1:ℝ) ≤ |(a1:ℝ) * (q2:ℝ) - (a2:ℝ) * (q1:ℝ)| := by exact_mod_cast hab
    have hprod := mul_pos hq1 hq2
    have hsmall : (q1:ℝ)*(q2:ℝ) ≤ (Q:ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul hle1 hle2 hq2.le hQr.le
    calc
      _ ≤ (1:ℝ)/((q1:ℝ)*(q2:ℝ)) := div_le_div_of_nonneg_left zero_le_one hprod hsmall
      _ ≤ |(a1:ℝ)*(q2:ℝ)-(a2:ℝ)*(q1:ℝ)|/((q1:ℝ)*(q2:ℝ)) :=
        div_le_div_of_nonneg_right hR hprod.le
      _ = _ := by rw [← abs_of_pos hprod, ← abs_div]; congr 1; field_simp
  refine ⟨D, ?_, ?_⟩
  · intro hsmall a1 a2 q1 q2 alpha h1 h1Q h2 h2Q hne hboth
    have hD := D a1 a2 q1 q2 h1 h1Q h2 h2Q hne
    have hgap : |(a1:ℝ)/(q1:ℝ)-(a2:ℝ)/(q2:ℝ)| < 2*delta := by
      have htri := abs_sub_le ((a1:ℝ)/(q1:ℝ)) alpha ((a2:ℝ)/(q2:ℝ))
      rw [abs_sub_comm ((a1:ℝ)/(q1:ℝ)) alpha] at htri
      linarith only [htri,hboth.1,hboth.2]
    have hbound : 2*delta < (1:ℝ)/(Q:ℝ)^2 :=
      (lt_div_iff₀ (pow_pos hQr 2)).2 hsmall
    exact (not_lt_of_ge hD) (lt_trans hgap hbound)
  · calc
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, (Q:ℝ)*(2*delta) := by
        refine Finset.sum_le_sum (fun q hq => ?_)
        have hle : (Nat.totient q : ℝ) ≤ Q := by
          exact_mod_cast le_trans (Nat.totient_le q) (Finset.mem_Icc.mp hq).2
        exact mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (Q:ℝ)*((Q:ℝ)*(2*delta)) := by simp [Nat.card_Icc]
      _ = _ := by ring
