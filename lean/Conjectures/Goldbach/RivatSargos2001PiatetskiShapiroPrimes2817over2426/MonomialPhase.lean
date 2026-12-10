import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

namespace RivatSargos2001

noncomputable section

def monomialSlope (γ u x : ℝ) : ℝ := -u*γ*x^(γ-1)

def monomialCurvature (γ u x : ℝ) : ℝ := u*γ*(1-γ)*x^(γ-2)

def monomialStation (γ u ν : ℝ) : ℝ := (-ν/(u*γ))^(1/(γ-1))

theorem station_spec {γ u ν : ℝ} (hg : 0 < γ) (hg' : γ < 1)
    (hu : 0 < u) (hν : ν < 0) :
    0 < monomialStation γ u ν ∧ monomialSlope γ u (monomialStation γ u ν) = ν := by
  have hb : 0 < -ν/(u*γ) := div_pos (by linarith) (mul_pos hu hg)
  have he : γ-1 ≠ 0 := by linarith
  refine ⟨Real.rpow_pos_of_pos hb _, ?_⟩
  unfold monomialStation monomialSlope
  rw [← Real.rpow_mul hb.le, show 1/(γ-1)*(γ-1) = 1 by field_simp, Real.rpow_one]
  field_simp

theorem monomialSlope_strict {γ u : ℝ} (hg : 0 < γ) (hg' : γ < 1) (hu : 0 < u) :
    StrictMonoOn (monomialSlope γ u) (Set.Ioi 0) := by
  intro a ha b _ hab
  exact mul_lt_mul_of_neg_left (Real.rpow_lt_rpow_of_neg ha hab (by linarith))
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hu) hg)

theorem station_between {γ u a b : ℝ} (hg : 0 < γ) (hg' : γ < 1) (hu : 0 < u)
    (ha : 0 < a) (hb : 0 < b) {ν : ℤ}
    (hν : ν ∈ Finset.Ioo ⌊monomialSlope γ u a⌋ ⌈monomialSlope γ u b⌉) :
    monomialStation γ u ν ∈ Set.Ioo a b ∧
      monomialSlope γ u (monomialStation γ u ν) = ν := by
  have h₁ := Int.floor_lt.mp (Finset.mem_Ioo.mp hν).1
  have h₂ := Int.lt_ceil.mp (Finset.mem_Ioo.mp hν).2
  have hb' : monomialSlope γ u b < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hu) hg)
      (Real.rpow_pos_of_pos hb _)
  obtain ⟨hx, he⟩ := station_spec hg hg' hu (h₂.trans hb')
  have hm := monomialSlope_strict hg hg' hu
  refine ⟨⟨?_, ?_⟩, he⟩
  · exact (hm.lt_iff_lt ha hx).mp (h₁.trans_eq he.symm)
  · exact (hm.lt_iff_lt hx hb).mp (he.trans_lt h₂)

theorem stationary_phase_eq {γ u ν x : ℝ} (hx : 0 < x) (hs : monomialSlope γ u x = ν) :
    -u*x^γ - ν*x = -(1-γ)*u*x^γ := by
  have hpow : x^(γ-1) * x = x^γ := by
    nth_rw 2 [← Real.rpow_one x]
    rw [← Real.rpow_add hx]
    congr 1
    ring
  rw [← hs, monomialSlope]
  linear_combination (u*γ) * hpow

/-- On a dyadic interval the curvature of the negative monomial varies by a factor at most four. -/
theorem curvature_bounds {γ u M t : ℝ} (hg : 0 < γ) (hg' : γ < 1) (hu : 0 < u)
    (hM : 0 < M) (ht : t ∈ Set.Icc M (2*M)) :
    monomialCurvature γ u M/4 ≤ monomialCurvature γ u t ∧
      monomialCurvature γ u t ≤ 4*(monomialCurvature γ u M/4) := by
  have ht0 := hM.trans_le ht.1
  have hneg : γ-2 ≤ 0 := by linarith
  have hcoeff : 0 ≤ u*γ*(1-γ) := by positivity
  have hlo := Real.rpow_le_rpow_of_nonpos ht0 ht.2 hneg
  have hhi := Real.rpow_le_rpow_of_nonpos hM ht.1 hneg
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hM.le] at hlo
  have h2 : (1/4 : ℝ) ≤ 2^(γ-2) := by
    calc
      (1/4 : ℝ) = 2^(-2 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hh := (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hM.le _)).trans hlo
  unfold monomialCurvature
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hh hcoeff]
  · linarith only [mul_le_mul_of_nonneg_left hhi hcoeff]

def monomialThird (γ u x : ℝ) : ℝ := u*γ*(1-γ)*(γ-2)*x^(γ-3)
def monomialFourth (γ u x : ℝ) : ℝ := u*γ*(1-γ)*(γ-2)*(γ-3)*x^(γ-4)
def monomialFifth (γ u x : ℝ) : ℝ := u*γ*(1-γ)*(γ-2)*(γ-3)*(γ-4)*x^(γ-5)

private theorem scaled_rpow_deriv (C r x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => C*t^r) (C*r*x^(r-1)) x := by
  simpa only [mul_assoc] using (Real.hasDerivAt_rpow_const (p := r) (Or.inl hx.ne')).const_mul C

theorem monomial_derivatives {x : ℝ} (hx : 0 < x) (γ u : ℝ) :
    HasDerivAt (fun t : ℝ => -u*t^γ) (monomialSlope γ u x) x ∧
    HasDerivAt (monomialSlope γ u) (monomialCurvature γ u x) x ∧
    HasDerivAt (monomialCurvature γ u) (monomialThird γ u x) x ∧
    HasDerivAt (monomialThird γ u) (monomialFourth γ u x) x ∧
    HasDerivAt (monomialFourth γ u) (monomialFifth γ u x) x := by
  refine ⟨scaled_rpow_deriv _ _ _ hx, ?_, ?_, ?_, ?_⟩
  · exact (scaled_rpow_deriv (-u*γ) (γ-1) x hx).congr_deriv (by
      unfold monomialCurvature; rw [show γ-1-1=γ-2 by ring]; ring)
  · exact (scaled_rpow_deriv (u*γ*(1-γ)) (γ-2) x hx).congr_deriv (by
      unfold monomialThird; rw [show γ-2-1=γ-3 by ring])
  · exact (scaled_rpow_deriv (u*γ*(1-γ)*(γ-2)) (γ-3) x hx).congr_deriv (by
      unfold monomialFourth; rw [show γ-3-1=γ-4 by ring])
  · exact (scaled_rpow_deriv (u*γ*(1-γ)*(γ-2)*(γ-3)) (γ-4) x hx).congr_deriv (by
      unfold monomialFifth; rw [show γ-4-1=γ-5 by ring])

theorem higher_monomial_bounds {γ u M t : ℝ} (hg : 0 < γ) (hg' : γ < 1) (hu : 0 < u)
    (hM : 0 < M) (ht : t ∈ Set.Icc M (2*M)) :
    let lam := monomialCurvature γ u M / 4
    |monomialThird γ u t| ≤ 8*lam/M ∧
    |monomialFourth γ u t| ≤ 24*lam/M^2 ∧
    |monomialFifth γ u t| ≤ 96*lam/M^3 := by
  let l := monomialCurvature γ u M / 4
  change _ ≤ 8*l/M ∧ _ ≤ 24*l/M^2 ∧ _ ≤ 96*l/M^3
  have ht0 := hM.trans_le ht.1
  have hl : 0 ≤ l := by dsimp [l, monomialCurvature]; positivity
  have hcurv : |monomialCurvature γ u t| ≤ 4*l := by
    rw [abs_of_nonneg (by unfold monomialCurvature; positivity)]
    exact (curvature_bounds hg hg' hu hM ht).2
  have hnext (r k : ℝ) (hk : k=r-1) : t^k*t=t^r := by
    rw [hk, Real.rpow_sub ht0, Real.rpow_one, div_mul_cancel₀ _ ht0.ne']
  have h3 : monomialThird γ u t*t = monomialCurvature γ u t*(γ-2) := by
    unfold monomialThird monomialCurvature
    linear_combination (u*γ*(1-γ)*(γ-2)) * hnext (γ-2) (γ-3) (by ring)
  have h4 : monomialFourth γ u t*t = monomialThird γ u t*(γ-3) := by
    unfold monomialFourth monomialThird
    linear_combination (u*γ*(1-γ)*(γ-2)*(γ-3)) * hnext (γ-3) (γ-4) (by ring)
  have h5 : monomialFifth γ u t*t = monomialFourth γ u t*(γ-4) := by
    unfold monomialFifth monomialFourth
    linear_combination (u*γ*(1-γ)*(γ-2)*(γ-3)*(γ-4)) * hnext (γ-4) (γ-5) (by ring)
  have step (a b p C B : ℝ) (he : a*t=b*p) (hp : |p| ≤ B) (hb : |b| ≤ C) :
      |a| * M ≤ C*B := calc
    _ ≤ |a| * t := mul_le_mul_of_nonneg_left ht.1 (abs_nonneg _)
    _ = |b| * |p| := by simpa only [abs_mul, abs_of_pos ht0] using congrArg abs he
    _ ≤ _ := mul_le_mul hb hp (abs_nonneg _) ((abs_nonneg _).trans hb)
  have b3 := step _ _ _ _ 2 h3 (abs_le.mpr ⟨by linarith, by linarith⟩) hcurv
  have b4 := step _ _ _ _ 3 h4 (abs_le.mpr ⟨by linarith, by linarith⟩) le_rfl
  have b5 := step _ _ _ _ 4 h5 (abs_le.mpr ⟨by linarith, by linarith⟩) le_rfl
  have hb4 := mul_le_mul_of_nonneg_right b4 hM.le
  have hb5 := mul_le_mul_of_nonneg_right b5 (sq_nonneg M)
  refine ⟨(le_div_iff₀ hM).mpr (by linarith only [b3]), ?_, ?_⟩
  · apply (le_div_iff₀ (sq_pos_of_pos hM)).mpr
    linarith only [hb4, b3]
  · apply (le_div_iff₀ (pow_pos hM 3)).mpr
    linarith only [hb5, hb4, b3]

/-- Closed form of the Legendre phase, expressed in the positive dual frequency. -/
theorem monomial_dual_phase {γ u v : ℝ} (hg : 0 < γ) (hg' : γ < 1)
    (hu : 0 < u) (hv : 0 < v) :
    (1-γ)*u*(monomialStation γ u (-v))^γ =
      ((1-γ)*γ^(γ/(1-γ))) * u^(1/(1-γ)) * v^(-γ/(1-γ)) := by
  have hd : 1-γ ≠ 0 := by linarith
  have hd' : γ-1 ≠ 0 := by linarith
  have hbase := div_pos (a := v) hv (mul_pos hu hg)
  unfold monomialStation
  rw [neg_neg, ← Real.rpow_mul hbase.le, show 1/(γ-1)*γ = -(γ/(1-γ)) by
    field_simp; ring, Real.rpow_neg hbase.le, Real.div_rpow hv.le (mul_pos hu hg).le,
    Real.mul_rpow hu.le hg.le, inv_div, neg_div, Real.rpow_neg hv.le,
    show 1/(1-γ) = 1+γ/(1-γ) by field_simp; ring,
    Real.rpow_add hu, Real.rpow_one]
  ring

/-- The logarithmic error in the B process only sees the upper frequency scale. -/
theorem monomial_slope_span {γ u M a b : ℝ} (hg : 0 < γ) (hg' : γ < 1)
    (hu : 0 < u) (hM : 0 < M) (ha : M ≤ a) (hb : 0 < b) :
    monomialSlope γ u b - monomialSlope γ u a ≤ u*M^(γ-1) := by
  have hpow := Real.rpow_le_rpow_of_nonpos hM ha (show γ-1 ≤ 0 by linarith)
  have ha0 := Real.rpow_nonneg (hM.trans_le ha).le (γ-1)
  have hb0 := Real.rpow_nonneg hb.le (γ-1)
  have h1 : γ*a^(γ-1) ≤ M^(γ-1) :=
    (mul_le_of_le_one_left ha0 hg'.le).trans hpow
  unfold monomialSlope
  linarith only [mul_le_mul_of_nonneg_left h1 hu.le, mul_nonneg (mul_pos hu hg).le hb0]

end

end RivatSargos2001

