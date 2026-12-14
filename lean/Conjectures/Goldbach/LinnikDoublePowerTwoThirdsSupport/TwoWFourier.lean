import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoGridSum

/- TwoWFourier -/
section

/-! Discrete Fourier inversion for periodic weights and the frequency-shift
expansion of `wave W N L f`, using `phase` from `LinnikK3GrhOutsideL2Mass.DyadicWindow`
and `fourier_P` from `TwoFourier`. -/

namespace Lin2
open LinnikK3Outside.SteppedVariance Finset
noncomputable section

def wCoeff (H : ℕ) (W : ℕ → ℝ) (j : ℕ) : ℂ :=
  (H : ℂ)⁻¹ * ∑ n ∈ range H, (W n : ℂ) * phase (-((n : ℝ) * j / H))

private lemma phase_int (k : ℤ) : phase (k : ℝ) = 1 := by
  unfold phase
  rw [show (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma phase_pow_nat (t : ℝ) (k : ℕ) : phase t ^ k = phase ((k : ℝ) * t) := by
  induction k with
  | zero => simp [phase]
  | succ k ih =>
    rw [pow_succ, ih, ← phase_add]
    push_cast
    congr 1
    ring

private lemma phase_eq_one_imp_int {t : ℝ} (h : phase t = 1) : ∃ k : ℤ, t = k := by
  unfold phase at h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht : (t : ℂ) = (k : ℂ) := by
    apply mul_right_cancel₀ hpi
    calc
      (t : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
        = (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
  exact_mod_cast ht

private lemma periodic_mod {H : ℕ} {W : ℕ → ℝ} (hw : Function.Periodic W H) (n : ℕ) :
    W (n % H) = W n := by
  have hadd (r k : ℕ) : W (r + k * H) = W r := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← add_assoc, hw, ih]
  calc
    W (n % H) = W (n % H + (n / H) * H) := (hadd (n % H) (n / H)).symm
    _ = W n := by rw [mul_comm, Nat.mod_add_div]

private lemma sum_phase_div {H : ℕ} (hH : 0 < H) {n m : ℕ} (hm : m < H) :
    (∑ j ∈ range H, phase (((n : ℝ) - m) * j / H)) = if m = n % H then (H : ℂ) else 0 := by
  have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  let ω : ℂ := phase (((n : ℝ) - m) / H)
  have hterm (j : ℕ) : phase (((n : ℝ) - m) * j / H) = ω ^ j := by
    dsimp only [ω]
    rw [phase_pow_nat]
    congr 1
    ring
  simp_rw [hterm]
  split_ifs with hmn
  · have hω : ω = 1 := by
      dsimp only [ω]
      have hdiv : (H : ℝ) * (n / H : ℕ) + (n % H : ℕ) = (n : ℝ) := by
        exact_mod_cast Nat.div_add_mod n H
      have harg : ((n : ℝ) - m) / H = (((n / H : ℕ) : ℤ) : ℝ) := by
        rw [hmn, Int.cast_natCast]
        field_simp [hH_ne]
        linarith
      rw [harg]
      exact phase_int (n / H : ℕ)
    simp [hω]
  · have hpow : ω ^ H = 1 := by
      dsimp only [ω]
      rw [phase_pow_nat, mul_div_cancel₀ _ hH_ne]
      simpa using phase_int ((n : ℤ) - m)
    have hne : ω ≠ 1 := by
      intro hω
      obtain ⟨k, hk⟩ := phase_eq_one_imp_int hω
      have hreal : (n : ℝ) - m = k * H := by
        have := (div_eq_iff hH_ne).mp hk
        simpa [mul_comm] using this
      have hint : (n : ℤ) - m = k * H := by exact_mod_cast hreal
      have hdiv : (H : ℤ) * (n / H : ℕ) + (n % H : ℕ) = (n : ℤ) := by
        exact_mod_cast Nat.div_add_mod n H
      have hmod : ((n % H : ℕ) : ℤ) < H := by exact_mod_cast Nat.mod_lt n hH
      have hm' : (m : ℤ) < H := by exact_mod_cast hm
      have hH' : (0 : ℤ) < H := by exact_mod_cast hH
      have hdiff : ((n % H : ℕ) : ℤ) - m = (H : ℤ) * (k - (n / H : ℕ)) := by linarith
      have hr : k - (n / H : ℕ) = 0 := by
        by_contra hr0
        rcases lt_or_gt_of_ne hr0 with hlt | hgt
        · have hle : (H : ℤ) * (k - (n / H : ℕ)) ≤ -H := by nlinarith
          linarith
        · have hge : (H : ℤ) ≤ (H : ℤ) * (k - (n / H : ℕ)) := by nlinarith
          linarith
      rw [hr, mul_zero] at hdiff
      exact hmn (by exact_mod_cast (by linarith : (m : ℤ) = ((n % H : ℕ) : ℤ)))
    have hgeom := geom_sum_mul ω H
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)

theorem w_inversion {H : ℕ} (hH : 0 < H) {W : ℕ → ℝ} (hw : Function.Periodic W H) (n : ℕ) :
    (W n : ℂ) = ∑ j ∈ range H, wCoeff H W j * phase ((n : ℝ) * j / H) := by
  have hH0 : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  symm
  calc
    ∑ j ∈ range H, wCoeff H W j * phase ((n : ℝ) * j / H)
      = (H : ℂ)⁻¹ * ∑ j ∈ range H, ∑ m ∈ range H,
          (W m : ℂ) * phase (((n : ℝ) - m) * j / H) := by
        simp only [wCoeff, mul_assoc, ← mul_sum, sum_mul]
        congr 1
        refine sum_congr rfl fun j _ => sum_congr rfl fun m _ => ?_
        rw [← phase_add]
        congr 2
        ring
    _ = (H : ℂ)⁻¹ * ∑ m ∈ range H, (W m : ℂ) *
          ∑ j ∈ range H, phase (((n : ℝ) - m) * j / H) := by
        rw [sum_comm]
        simp_rw [← mul_sum]
    _ = (H : ℂ)⁻¹ * ∑ m ∈ range H, (W m : ℂ) * (if m = n % H then (H : ℂ) else 0) := by
        congr 1
        refine sum_congr rfl fun m hm => ?_
        rw [sum_phase_div hH (mem_range.mp hm)]
    _ = (H : ℂ)⁻¹ * ((W (n % H) : ℂ) * (H : ℂ)) := by
        congr 1
        rw [sum_eq_single_of_mem (n % H) (mem_range.mpr (Nat.mod_lt n hH))]
        · simp
        · intro m _ hm
          simp [hm]
    _ = (W (n % H) : ℂ) := by
        rw [mul_comm (W (n % H) : ℂ) (H : ℂ), inv_mul_cancel_left₀ hH0]
    _ = (W n : ℂ) := by
        rw [periodic_mod hw n]

theorem wave_eq {H : ℕ} (hH : 0 < H) {W : ℕ → ℝ} (hw : Function.Periodic W H)
    {N : ℕ} {f : ℕ → ℝ} (hf : Small N f) (L : ℕ) (x : ℝ) :
    wave W N L f x =
      ∑ j ∈ range H, wCoeff H W j * (z L (x + (j : ℝ) / H) * sharpSum N f (x + (j : ℝ) / H)) := by
  calc
    wave W N L f x
      = ∑ n ∈ Icc 1 (pad N L), (W n : ℂ) * (P L f n : ℂ) * phase ((n : ℝ) * x) := by
        unfold wave sharpSum weighted
        refine sum_congr rfl fun n _ => ?_
        push_cast
        rfl
    _ = ∑ n ∈ Icc 1 (pad N L), ∑ j ∈ range H,
          wCoeff H W j * ((P L f n : ℂ) * phase ((n : ℝ) * (x + (j : ℝ) / H))) := by
        refine sum_congr rfl fun n _ => ?_
        rw [w_inversion hH hw n, sum_mul, sum_mul]
        refine sum_congr rfl fun j _ => ?_
        have hph : phase ((n : ℝ) * j / H) * phase ((n : ℝ) * x) =
            phase ((n : ℝ) * (x + (j : ℝ) / H)) := by
          rw [← phase_add]
          congr 1
          ring
        calc
          wCoeff H W j * phase ((n : ℝ) * j / H) * (P L f n : ℂ) * phase ((n : ℝ) * x)
            = wCoeff H W j * ((P L f n : ℂ) * (phase ((n : ℝ) * j / H) * phase ((n : ℝ) * x))) := by
              ring
          _ = wCoeff H W j * ((P L f n : ℂ) * phase ((n : ℝ) * (x + (j : ℝ) / H))) := by
              rw [hph]
    _ = ∑ j ∈ range H, wCoeff H W j * sharpSum (pad N L) (P L f) (x + (j : ℝ) / H) := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [← mul_sum]
        rfl
    _ = ∑ j ∈ range H, wCoeff H W j * (z L (x + (j : ℝ) / H) * sharpSum N f (x + (j : ℝ) / H)) := by
        refine sum_congr rfl fun j _ => ?_
        rw [fourier_P hf L (x + (j : ℝ) / H)]

end
end Lin2

end
