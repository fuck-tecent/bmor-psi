import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.VaughanBoxes
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Generators
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.MinorScale
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Torsion
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.TypeIShift

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.TypeI (Apache-2.0). -/

open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

/-- On a minor arc some basis displacement has a large phase at each small norm. -/
private theorem typeI_freq {q Q X : ℕ} {t : Fr K}
    (hq : 0 < q) (hqQ : q ≤ Q) (ht : ¬ major Q X t) :
    ∃ i : Idx K, (Q : ℝ) / X ≤ ‖wave t (q • RingOfIntegers.basis K i) - 1‖ := by
  have hn : ¬ width (q • t) ≤ (Q : ℝ) / X := mt (major_of_width_nsmul_le hq hqQ) ht
  rw [width_le_iff (by positivity)] at hn
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  refine ⟨i, ?_⟩
  rw [wave_nsmul, ← wave_nsmul_left]
  exact hi.le.trans ((le_mul_of_one_le_left (norm_nonneg _)
    (by norm_num : (1 : ℝ) ≤ 4)).trans (norm_wave_sub_one_ge _ _))

private theorem typeI_term {q Q X d : ℕ} {C Z D : ℝ} {z : ℂ} (hX : 0 < X)
    (hC : 1 ≤ C) (hq : (q : ℝ) ≤ Z) (hD : (Q : ℝ) / X ≤ D)
    (he : ‖z‖ * D ≤ C * q * Real.log (X : ℝ) * (X : ℝ) ^ d / X) :
    ‖z‖ * Q ≤ C * Z * Real.log (X : ℝ) * (X : ℝ) ^ d := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have ha := (mul_le_mul_of_nonneg_left hD (norm_nonneg z)).trans he
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hx] at ha
  exact ha.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (zero_le_one.trans hC))
      (Real.log_natCast_nonneg _)) (by positivity))

/-- Sum the absolute values over the short outer range. -/
private theorem typeI_total {B X Q : ℕ} {C H Z : ℝ} (hQ : 1 ≤ Q)
    (hC : 1 ≤ C) (hZ : 0 ≤ Z) (hlog : 1 ≤ Real.log (X : ℝ))
    (hlarge : H * C * Z ^ 3 * Real.log (X : ℝ) * Real.log (X : ℝ) ^ B ≤ (Q : ℝ))
    (T : Finset (Ideal (𝓞 K))) (hcard : (T.card : ℝ) ≤ H * Z)
    (a f : Ideal (𝓞 K) → ℂ)
    (ha : ∀ I ∈ T, ‖a I‖ ≤ Z)
    (hf : ∀ I ∈ T, ‖f I‖ * Q ≤ C * Z * Real.log (X : ℝ) * (X : ℝ) ^ deg K) :
    ‖∑ I ∈ T, a I * f I‖ ≤ skipBound K B X := by
  have hq : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hc := zero_lt_one.trans_le hC
  have hl := zero_lt_one.trans_le hlog
  apply le_of_mul_le_mul_right _ hq
  calc
    _ ≤ (∑ I ∈ T, ‖a I * f I‖) * (Q : ℝ) :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) hq.le
    _ ≤ ∑ _I ∈ T, Z * (C * Z * Real.log (X : ℝ) * (X : ℝ) ^ deg K) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun I hI => ?_
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (ha I hI) (hf I hI) (by positivity) hZ
    _ ≤ H * Z * (Z * (C * Z * Real.log (X : ℝ) * (X : ℝ) ^ deg K)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ _ := by
      rw [skipBound, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hl _)]
      convert mul_le_mul_of_nonneg_right hlarge (show 0 ≤ (X : ℝ) ^ deg K by positivity)
        using 1 <;> ring

/-- Both Type I sums have any prescribed logarithmic saving for every fixed
power of the logarithm in the short factors. -/
theorem typeI_bound (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (c : ℤ) (hc : geoConst K + 1 ≤ |(c : ℝ)|) (B D : ℕ) :
    ∃ A : ℕ, ∀ᶠ X : ℕ in atTop, ∀ t : Fr K, ¬ major (scale A X) X t →
      ‖vaughanTypeIa (scale D X) c X t‖ ≤ skipBound K B X ∧
      ‖vaughanTypeIb (scale D X) c X t‖ ≤ skipBound K B X := by
  obtain ⟨C, hC, hshift⟩ := typeI_shift K c hc
  obtain ⟨H, hH, hcard⟩ := card_idealBall_le K
  let A := D * 2 * 3 + 1 + B + 1
  refine ⟨A, ?_⟩
  filter_upwards [Minor.log_ge 1, eventually_ge_atTop 2,
    Minor.scale_large (D * 2 * 3 + 1 + B) (H * C)] with X hlog hX hscale
  intro t ht
  let U := scale D X
  let Q := scale A X
  let Z := Real.log (X : ℝ) ^ (D * 2)
  have hL := zero_lt_one.trans_le hlog
  have hZ : 1 ≤ Z := one_le_pow₀ hlog
  have hZ0 := zero_le_one.trans hZ
  have hQ : 1 ≤ Q := Minor.scale_pos A hlog
  have hlarge : H * C * Z ^ 3 * Real.log (X : ℝ) * Real.log (X : ℝ) ^ B ≤ (Q : ℝ) := by
    rw [pow_add _ _ B, pow_succ _ (D * 2 * 3), pow_mul _ _ 3] at hscale
    dsimp [Z, Q, A]
    convert hscale using 1
    ring
  have hU2 : ((U * U : ℕ) : ℝ) ≤ Z := by
    rw [Nat.cast_mul, ← sq]
    dsimp [Z]
    rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Minor.scale_le D X) _
  have hU : (U : ℝ) ≤ Z := (Nat.cast_le.mpr (Nat.le_mul_self U)).trans hU2
  have hUQ : U * U ≤ Q :=
    (Nat.le_floor hU2).trans (Minor.scale_mono hlog (by unfold A; omega : D * 2 ≤ A))
  have hcard' (M : ℕ) (hm : (M : ℝ) ≤ Z) : ((idealBall K M).card : ℝ) ≤ H * Z :=
    (hcard M).trans (mul_le_mul_of_nonneg_left hm (zero_le_one.trans hH))
  have hshort (I : Ideal (𝓞 K)) (hi : I ∈ idealBall K (U * U)) :
      (‖∑ y ∈ quotientBox c X I, (Real.log (nrm y : ℝ) : ℂ) *
        (bump c X (gen I * y) : ℂ) * wave t (gen I * y)‖ * Q ≤
        C * Z * Real.log (X : ℝ) * (X : ℝ) ^ deg K) ∧
      (‖∑ y ∈ quotientBox c X I, (bump c X (gen I * y) : ℂ) * wave t (gen I * y)‖ * Q ≤
        C * Z * Real.log (X : ℝ) * (X : ℝ) ^ deg K) := by
    obtain ⟨h0, hu⟩ := mem_idealBall.mp hi
    have hp : 0 < nrm (gen I) := (nrm_gen I).symm ▸ absNorm_pos h0
    have hq : nrm (gen I) ≤ U * U := (nrm_gen I).trans_le hu
    have hqZ : (nrm (gen I) : ℝ) ≤ Z := (Nat.cast_le.mpr hq).trans hU2
    obtain ⟨i, hphase⟩ := typeI_freq hp (hq.trans hUQ) ht
    obtain ⟨ha, hb⟩ := hshift X hX (gen I) (gen_ne_zero h0) (quotientBox c X I)
      (fun _ => mem_quotientBox h0) t i
    have hpX : 0 < X := by omega
    exact ⟨typeI_term hpX hC hqZ hphase ha, typeI_term hpX hC hqZ hphase hb⟩
  constructor
  · unfold vaughanTypeIa
    refine typeI_total hQ hC hZ0 hlog hlarge _ (hcard' U hU) _ _ ?_ ?_
    · intro I _
      rw [Complex.norm_intCast]
      exact le_trans (by exact_mod_cast idealMu_abs_le_one I) hZ
    · intro I hi
      obtain ⟨h0, hu⟩ := mem_idealBall.mp hi
      exact (hshort I (mem_idealBall.mpr ⟨h0, hu.trans (Nat.le_mul_self U)⟩)).1
  · unfold vaughanTypeIb
    refine typeI_total hQ hC hZ0 hlog hlarge _ (hcard' (U * U) hU2) _ _ ?_
      (fun I hi => (hshort I hi).2)
    intro I hi
    obtain ⟨h0, hu⟩ := mem_idealBall.mp hi
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hp : 0 < (Ideal.absNorm I : ℝ) := by exact_mod_cast absNorm_pos h0
    exact (abs_vaughanCoeffB_le h0).trans
      ((Real.log_le_sub_one_of_pos hp).trans ((sub_le_self _ zero_le_one).trans
        ((Nat.cast_le.mpr hu).trans hU2)))

end CMGold
end
