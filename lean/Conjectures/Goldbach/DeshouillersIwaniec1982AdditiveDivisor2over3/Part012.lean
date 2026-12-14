import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part011
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part005

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979 Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 550000 in
def longitudinalCutoff (M Δ η : ℝ) (g a r : ℕ) : ℝ :=
  max 1 ((weilAPModulus g a r:ℝ)/(2*Real.pi*Δ)*M^η)

set_option maxHeartbeats 550000 in
/-- For the original smoothed additive divisor sum the only unevaluated
term is the explicit finite nonzero Poisson sum. Constants do not depend
on the shift, which is allowed to be as large as the cube root of M. -/
theorem smoothed_divisor_finite_reduction {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ N : ℕ, ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧ ∀ (h : ℕ) {M Δ A B : ℝ}, 1 ≤ h → 4 ≤ M →
      1 ≤ Δ → Δ ≤ M → (h:ℝ) ≤ M^(1/3:ℝ) → 0 ≤ A → 0 ≤ B →
      ∀ (W : ℝ → ℂ), ContDiff ℝ ∞ W → (∀ x ∉ Icc (M/2) (4*M), W x = 0) →
      W =ᶠ[𝓝 (M/2)] 0 → W =ᶠ[𝓝 (4*M)] 0 → (∀ x, ‖W x‖ ≤ A) →
      (∀ i ≤ N+2, ∀ x ∈ Icc (M/2) (4*M), Δ^i*‖iteratedDeriv i W x‖ ≤ B) →
      ‖(∑ m ∈ Finset.Icc 1 ⌊4*M⌋₊, ((m.divisors.card*(m+h).divisors.card:ℕ):ℂ) * W (m:ℝ)) -
        (∫ x in (M/2)..(4*M), W x * ((estermannC2 h : ℂ) * (Real.log x)^2 +
          (estermannC1 h : ℂ)*Real.log x + (estermannC0 h : ℂ))) -
        finiteLongitudinalSum h M W (longitudinalCutoff M Δ η)‖ ≤
        C*A*M^(2/3+δ:ℝ) + D*(h.divisors.card:ℝ)*B := by
  obtain ⟨N,K,hK,htail⟩ := doublePoisson_longitudinal_truncation hη
  obtain ⟨C,hC,hzero⟩ := zero_mode_two_thirds δ hδ
  have hZ : 0 ≤ reciprocalSquareMass := tsum_nonneg fun k : ℤ => inv_nonneg.mpr (sq_nonneg _)
  refine ⟨N,C,128000*K*reciprocalSquareMass,hC,by positivity,?_⟩
  intro h M Δ A B hh hM hΔ hΔM hhM hA hB W hW hs hL hR hA' hJ
  have hm1 : 1 ≤ M := by linarith
  have hm0 := one_pos.trans_le hm1
  have hh' : (h:ℝ) ≤ M := hhM.trans (by simpa only [Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1/3:ℝ) ≤ 1)))
  have hW2 : ContDiff ℝ 2 W := hW.of_le (by decide)
  have he := shiftedDivisor_eq_doublePoisson (γ:=0) hh hM W hW2 hs
  have hz := hzero (γ:=0) hh hM hhM hA hW2 hs hA'
  simp only [zero_div,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] at he hz
  have ht := htail h hΔ hΔM hh' hB W hW hs hL hR hJ (longitudinalCutoff M Δ η)
    (fun g a r _ _ _ => ⟨lt_of_lt_of_le zero_lt_one (le_max_left _ _),le_max_right _ _⟩)
  rw [he,show ∀ z n p f : ℂ, z+n-p-f = (z-p)+(n-f) by intros; ring]
  apply (norm_add_le ..).trans
  refine (add_le_add hz ht).trans_eq ?_
  rw [show (2/3:ℝ)+δ = 1+(-(1/3:ℝ)+δ) by ring,Real.rpow_add hm0 1 (-(1/3:ℝ)+δ),Real.rpow_one]
  ring
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Complex HeathBrown1979 Filter
open scoped ContDiff Topology
noncomputable section

/-- The finite cutoff can be replaced by a common upper cutoff on each
dyadic arithmetic box. This removes the dependence of the truncation
threshold on the running radius before applying the second Poisson step. -/
theorem change_longitudinal_cutoff {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℕ) {M Δ B : ℝ}, 1 ≤ Δ → Δ ≤ M → (h:ℝ) ≤ M → 0 ≤ B →
      ∀ (W : ℝ → ℂ), ContDiff ℝ ∞ W → (∀ x ∉ Icc (M/2) (4*M), W x = 0) →
      W =ᶠ[𝓝 (M/2)] 0 → W =ᶠ[𝓝 (4*M)] 0 →
      (∀ i ≤ N+2, ∀ x ∈ Icc (M/2) (4*M), Δ^i*‖iteratedDeriv i W x‖ ≤ B) →
      ∀ H : ℕ → ℕ → ℕ → ℝ, (∀ g a r, 0 < g → 0 < a → 0 < r → longitudinalCutoff M Δ η g a r ≤ H g a r) →
      ‖finiteLongitudinalSum h M W (longitudinalCutoff M Δ η) - finiteLongitudinalSum h M W H‖ ≤
        C*h.divisors.card*B := by
  obtain ⟨N,K,hK,HK⟩ := doublePoisson_longitudinal_truncation hη
  have hZ : 0 ≤ reciprocalSquareMass := tsum_nonneg fun k : ℤ => inv_nonneg.mpr (sq_nonneg _)
  refine ⟨N,256000*K*reciprocalSquareMass,by positivity,?_⟩
  intro h M Δ B hΔ hΔM hh hB W hW hs hL hR hJ H hH
  have ht := HK h hΔ hΔM hh hB W hW hs hL hR hJ
  have h₁ := ht (longitudinalCutoff M Δ η) (fun g a r _ _ _ =>
    ⟨lt_of_lt_of_le zero_lt_one (le_max_left _ _),le_max_right _ _⟩)
  have h₂ := ht H (fun g a r hg ha hr => ⟨lt_of_lt_of_le zero_lt_one
    ((le_max_left _ _).trans (hH g a r hg ha hr)),(le_max_right _ _).trans (hH g a r hg ha hr)⟩)
  have hb := dist_triangle (finiteLongitudinalSum h M W (longitudinalCutoff M Δ η))
    (doublePoissonNonzeroSum h M 0 W) (finiteLongitudinalSum h M W H)
  simp only [dist_eq_norm] at hb
  rw [norm_sub_rev (finiteLongitudinalSum h M W (longitudinalCutoff M Δ η)) (doublePoissonNonzeroSum h M 0 W)] at hb
  exact hb.trans ((add_le_add h₁ h₂).trans_eq (by ring))
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real HeathBrown1979
open scoped ContDiff
noncomputable section

/-- A positive telescoping partition with a single smooth physical window. -/
def lowWindow (s : ℝ) := w0 (2*s-5/2)
def radialWindow (s : ℝ) := lowWindow s - lowWindow (2*s)
def radialScales (L : ℕ) := Finset.range (Nat.log 2 L+2)
def radialWeight (i : ℕ) (s : ℝ) := radialWindow (s/(2:ℝ)^i)

theorem lowWindow_one {s : ℝ} (hs : s ≤ 1) : lowWindow s = 1 :=
  w0_eq_one_of_le (by linarith)
theorem lowWindow_zero {s : ℝ} (hs : 3/2 ≤ s) : lowWindow s = 0 :=
  w0_eq_zero_of_ge (by linarith)

theorem radialWindow_smooth : ContDiff ℝ ∞ radialWindow := by
  have h : ContDiff ℝ ∞ lowWindow :=
    w0_contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact h.sub (h.comp (f:=fun s : ℝ => 2*s) (contDiff_const.mul contDiff_id))

theorem radialWindow_nonneg (s : ℝ) : 0 ≤ radialWindow s := by
  unfold radialWindow
  rcases le_total s 1 with h | h
  · rw [lowWindow_one h]
    exact sub_nonneg.mpr (w0_le_one _)
  · rw [lowWindow_zero (show 3/2 ≤ 2*s by linarith),sub_zero]
    exact w0_nonneg _

theorem radialWindow_support (s : ℝ) (hs : s ∉ Ioo (1/2:ℝ) (3/2)) : radialWindow s = 0 := by
  by_cases h : s ≤ 1/2
  · rw [radialWindow,lowWindow_one (by linarith),lowWindow_one (by linarith),sub_self]
  · have hh : 3/2 ≤ s := le_of_not_gt fun hh => hs ⟨lt_of_not_ge h,hh⟩
    rw [radialWindow,lowWindow_zero hh,lowWindow_zero (by linarith),sub_self]

theorem radialWeight_sum {L n : ℕ} (hn : 1 ≤ n) (hL : n ≤ L) :
    ∑ i ∈ radialScales L, radialWeight i n = 1 := by
  have step (m : ℕ) :
      ∑ i ∈ Finset.range (m+1), radialWeight i n =
      lowWindow ((n:ℝ)/(2:ℝ)^m) - lowWindow (2*n) := by
    induction m with
    | zero => simp [radialWeight,radialWindow]
    | succ m ih =>
      rw [Finset.sum_range_succ,ih]
      unfold radialWeight radialWindow
      have he : 2*((n:ℝ)/(2:ℝ)^(m+1)) = n/(2:ℝ)^m := by rw [pow_succ]; field_simp
      rw [he]
      ring
  have hlt := Nat.lt_pow_succ_log_self (by decide : 1<2) L
  have hp : (n:ℝ) ≤ (2:ℝ)^(Nat.log 2 L+1) := by exact_mod_cast hL.trans hlt.le
  have hge : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold radialScales
  rw [step,lowWindow_one ((div_le_one (by positivity)).mpr hp),lowWindow_zero (by linarith),sub_zero]

theorem radialWeight_upper {i : ℕ} {s : ℝ} (h : radialWeight i s ≠ 0) : s ≤ 2*(2:ℝ)^i := by
  have hh : s/(2:ℝ)^i ∈ Ioo (1/2:ℝ) (3/2) := by
    by_contra hn; exact h (radialWindow_support _ hn)
  have he := (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^i)).mp hh.2
  linarith [show 0 ≤ (2:ℝ)^i by positivity]
end
end DiAdditiveResearch.Arithmetic
end
