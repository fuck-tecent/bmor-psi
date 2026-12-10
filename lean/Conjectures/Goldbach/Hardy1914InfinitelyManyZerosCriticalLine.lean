import Main
import Conjectures.Goldbach.ZetaZeroCountExplicit

/- The line-location theorem is Levent Alpöge and Claude's `riemannZeta_eq_zero_re`
from `Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean`, Goldbach-Proofs
revision ab4ce21b0. The counting estimate is `Conjectures.Goldbach.ZetaZeroCountExplicit`
from `Conjectures/Goldbach/ZetaZeroCountExplicit.lean`, revision 6b63fd9ef. -/
theorem Conjectures.Goldbach.Hardy1914InfinitelyManyZerosCriticalLine :
    (letI := Classical.propDecidable;
    ∀ T0 : ℝ, ∃ t : ℝ, T0 < t ∧ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0) := by
  classical
  intro T0
  by_contra! h
  have upper (z : ℂ) (hpos : 0 < z.re) (hlt : z.re < 1) (hz : riemannZeta z = 0) :
      z.im ≤ T0 := by
    have hre : z.re = 1 / 2 := by
      apply riemannZeta_eq_zero_re z hz
      · rintro ⟨n, rfl⟩
        simp at hpos
        linarith [Nat.cast_nonneg (α := ℝ) n]
      · intro he; simp [he] at hlt
    by_contra! hT
    apply h z.im hT
    have he : (1 / 2 : ℂ) + (z.im : ℂ) * Complex.I = z := by
      apply Complex.ext <;> simp [hre]
    simpa only [he] using hz
  let Y := max 3 T0
  have hY : 3 ≤ Y := le_max_left _ _
  obtain ⟨Z, hZ, _⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit Y hY
  let C : ℝ := (∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ : ℕ)
  let K := 2*Real.pi*Real.exp 1
  have hK : 0 < K := by dsimp [K]; positivity
  let T := max (max Y (K*Real.exp 8)) (2*(C+8))
  have hYT : Y ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hbig : K*Real.exp 8 ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hC : 2*(C+8) ≤ T := le_max_right _ _
  have hT : 3 ≤ T := hY.trans hYT
  obtain ⟨Z', hZ', hcount⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T hT
  have hsame : Z' = Z := by
    ext z
    rw [hZ', hZ]
    constructor
    · rintro ⟨hp, hlt, hi, _, hz⟩
      exact ⟨hp, hlt, hi, (upper z hp hlt hz).trans (le_max_right _ _), hz⟩
    · rintro ⟨hp, hlt, hi, hi', hz⟩
      exact ⟨hp, hlt, hi, hi'.trans hYT, hz⟩
  rw [hsame] at hcount
  change |C-(T/(2*Real.pi)*Real.log (T/K)+7/8)| ≤ 0.2*Real.log T+5 at hcount
  have hlog : 8 ≤ Real.log (T/K) := by
    rw [← Real.log_exp 8]
    apply Real.log_le_log (Real.exp_pos _)
    apply (le_div_iff₀ hK).mpr
    rwa [mul_comm]
  have hp : 0 < 2*Real.pi := by positivity
  have hmul : T ≤ T/(2*Real.pi)*Real.log (T/K) := calc
    T = T/(2*Real.pi)*(2*Real.pi) := (div_mul_cancel₀ _ hp.ne').symm
    _ ≤ T/(2*Real.pi)*Real.log (T/K) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.pi_lt_four]) (div_nonneg (by linarith) hp.le)
  have hlo := (abs_le.mp hcount).1
  have hlog' := Real.log_le_sub_one_of_pos (by linarith : 0 < T)
  linarith
