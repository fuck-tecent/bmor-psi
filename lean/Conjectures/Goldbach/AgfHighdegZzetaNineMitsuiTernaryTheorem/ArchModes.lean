import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.ArchDirection
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.QCharBasic

/- The finite character fixes the shifts of the logarithmic frequencies.
Twisting by those shifts removes the action of the free units. Averaging
over roots of unity then selects the compatible frequencies. -/
open NumberField NumberField.Units
open scoped Classical
noncomputable section
namespace CMGoldNine

variable {K : Type} [Field K] [NumberField K] {d : 𝓞 K}

def charLin (χ : QChar d) (t : Fin (NumberField.Units.rank K) → ℝ) : ℝ :=
  ∑ i, t i * unitPhase (qCharEval χ (fundSystem K i : 𝓞 K))

def mode (χ : QChar d) (m : DIdx K → ℤ) (x : Arch K) : ℂ :=
  fourierWave m (archDir x) * circleE (-charLin χ (logCoord x))

def ModeCompat (χ : QChar d) (m : DIdx K → ℤ) : Prop :=
  ∀ u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) * mode χ m (emb (u : 𝓞 K)) = 1

theorem charLin_add (χ : QChar d) (s t : Fin (NumberField.Units.rank K) → ℝ) :
    charLin χ (s + t) = charLin χ s + charLin χ t := by
  simp only [charLin, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem charLin_basis (hd : d ≠ 0) (χ : QChar d) (j : Fin (NumberField.Units.rank K)) :
    circleE (charLin χ (Pi.single j 1)) = qCharEval χ (fundSystem K j : 𝓞 K) := by
  have h := dirE_unitPhase (qCharEval χ (fundSystem K j : 𝓞 K))
  rw [norm_qCharEval_unit hd, Complex.ofReal_one, one_mul] at h
  simpa [charLin, Pi.single_apply, ite_mul] using h

theorem charLin_one (d : 𝓞 K) (s : Fin (NumberField.Units.rank K) → ℝ) :
    charLin (1 : QChar d) s = 0 := by
  unfold charLin
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [qCharEval_one_apply, ite_eq_left (qIsCoprime_unit d (fundSystem K i))]
  simp [unitPhase]

theorem mode_norm (χ : QChar d) (m : DIdx K → ℤ) (x : Arch K) :
    ‖mode χ m x‖ = 1 := by
  rw [mode, norm_mul, norm_fourierWave, norm_circleE, one_mul]

theorem mode_ne_zero (χ : QChar d) (m : DIdx K → ℤ) (x : Arch K) :
    mode χ m x ≠ 0 := norm_ne_zero_iff.mp (by rw [mode_norm]; norm_num)

theorem mode_mul (χ : QChar d) (m : DIdx K → ℤ) {x y : Arch K}
    (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0) :
    mode χ m (x*y) = mode χ m x * mode χ m y := by
  rw [mode, mode, mode, dirWave_mul m hx hy, logCoord_mul hx hy,
    charLin_add, neg_add, circleE_add, mul_mul_mul_comm]

theorem mode_scale (χ : QChar d) (m : DIdx K → ℤ) {x : Arch K}
    (hx : ∀ v, x v ≠ 0) {r : ℝ} (hr : 0 < r) :
    mode χ m (r • x) = mode χ m x := by
  rw [mode, mode, archDir_smul hx hr, logCoord_smul hx hr]

theorem mode_apply_one (χ : QChar d) (m : DIdx K → ℤ) : mode χ m 1 = 1 := by
  have h : ∀ v, (1 : Arch K) v ≠ 0 := fun _ => one_ne_zero
  apply mul_left_cancel₀ (mode_ne_zero χ m 1)
  rw [← mode_mul χ m h h, mul_one, mul_one]

theorem mode_changeLevel {e : 𝓞 K} (h : d ∣ e) (χ : QChar d) (m : DIdx K → ℤ)
    (x : Arch K) : mode (qChangeLevel h χ) m x = mode χ m x := by
  simp only [mode, charLin, qChangeLevel_eval_of_isCoprime h χ (qIsCoprime_unit e _)]

theorem mode_one_eq (m : DIdx K → ℤ) (x : Arch K) :
    mode (1 : QChar d) m x = mode (1 : QChar (1:𝓞 K)) m x := by
  rw [mode, mode, charLin_one, charLin_one]

theorem mode_one_zero (d : 𝓞 K) (x : Arch K) : mode (1 : QChar d) 0 x = 1 := by
  simp [mode, charLin_one, fourierWave, circleE_zero]

theorem mode_compat_one_iff (m : DIdx K → ℤ) :
    ModeCompat (1 : QChar d) m ↔ ModeCompat (1 : QChar (1:𝓞 K)) m := by
  unfold ModeCompat
  apply forall_congr'
  intro u
  rw [mode_one_eq (d := d), qCharEval_one_apply, qCharEval_one_apply,
    ite_eq_left (qIsCoprime_unit d u), ite_eq_left (qIsCoprime_unit (1 : 𝓞 K) u)]

def modeUnit (χ : QChar d) (m : DIdx K → ℤ) : (𝓞 K)ˣ →* ℂ where
  toFun u := qCharEval χ (u : 𝓞 K) * mode χ m (emb (u : 𝓞 K))
  map_one' := by rw [Units.val_one, qCharEval_one, arch_emb_one, mode_apply_one, one_mul]
  map_mul' u v := by
    rw [Units.val_mul, qCharEval_mul, arch_emb_mul,
      mode_mul χ m (arch_emb_unit_ne_zero u) (arch_emb_unit_ne_zero v), mul_mul_mul_comm]

theorem modeUnit_apply (χ : QChar d) (m : DIdx K → ℤ) (u : (𝓞 K)ˣ) :
    modeUnit χ m u = qCharEval χ (u : 𝓞 K) * mode χ m (emb (u : 𝓞 K)) := rfl

variable [IsTotallyComplex K]

theorem modeUnit_fund (hd : d ≠ 0) (χ : QChar d) (m : DIdx K → ℤ)
    (j : Fin (NumberField.Units.rank K)) : modeUnit χ m (fundSystem K j) = 1 := by
  have he : fourierWave m (Pi.single (Sum.inl j) 1) = 1 := by
    have hi (n : ℤ) : circleE (n : ℝ) = 1 := by
      simpa [dirE_one] using dirE_int_mul n 1
    simp [fourierWave, Pi.single_apply, mul_ite, hi]
  have hlog : logCoord (emb (fundSystem K j : 𝓞 K)) = Pi.single j 1 := by
    funext i
    simp [logCoord_fund, Pi.single_apply, eq_comm]
  rw [modeUnit_apply, mode, archDir_fund, he, one_mul, hlog, dirE_neg, charLin_basis hd,
    mul_inv_cancel₀ ((qCharEval_ne_zero_iff χ _).mpr (qIsCoprime_unit d (fundSystem K j)))]

theorem modeCompat_iff_torsion (hd : d ≠ 0) (χ : QChar d) (m : DIdx K → ℤ) :
    ModeCompat χ m ↔ ∀ ζ : torsion K, modeUnit χ m ζ.val = 1 := by
  refine ⟨fun h ζ => h ζ.val, fun h => ?_⟩
  have hk : ⊤ ≤ (modeUnit χ m).ker := by
    rw [← closure_fundSystem_sup_torsion_eq_top K, sup_le_iff, Subgroup.closure_le]
    refine ⟨?_, fun u hu => MonoidHom.mem_ker.mpr (h ⟨u, hu⟩)⟩
    rintro _ ⟨i, rfl⟩
    exact MonoidHom.mem_ker.mpr (modeUnit_fund hd χ m i)
  intro u
  exact MonoidHom.mem_ker.mp (hk (Subgroup.mem_top u))

theorem sum_modeUnit_torsion [Fintype (torsion K)] (hd : d ≠ 0) (χ : QChar d) (m : DIdx K → ℤ) :
    ∑ ζ : torsion K, modeUnit χ m ζ.val =
      if ModeCompat χ m then (Fintype.card (torsion K) : ℂ) else 0 := by
  by_cases h : ModeCompat χ m
  · rw [ite_eq_left h]
    simp only [(modeCompat_iff_torsion hd χ m).mp h, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  rw [ite_eq_right h]
  obtain ⟨ζ, hζ⟩ := not_forall.mp (mt (modeCompat_iff_torsion hd χ m).mpr h)
  have hm : modeUnit χ m ζ.val * ∑ w : torsion K, modeUnit χ m w.val =
      ∑ w : torsion K, modeUnit χ m w.val := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft ζ) _ _ fun w => (map_mul _ _ _).symm
  exact (mul_eq_zero.mp (show (modeUnit χ m ζ.val - 1) *
      (∑ w : torsion K, modeUnit χ m w.val) = 0 by rw [sub_mul, hm, one_mul, sub_self])).resolve_left
        (sub_ne_zero.mpr hζ)

end CMGoldNine
end
