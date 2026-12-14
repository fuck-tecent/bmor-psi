import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.SWDerivative
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.SWRiesz
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.SWPrincipal

/- Adapted from zc635, QGold5SiegelWalfisz1, Apache-2.0.
Reduction to primitive quadratic characters and removal of the logarithmic
restriction on the parameter in the ideal prime number theorem. -/

open NumberField
open scoped Classical
noncomputable section
namespace CMGoldNine

private lemma uniform_vm_bound (K : Type) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p ^ 2} ℚ K] :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) →
        ‖∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I‖ ≤ C * X := by
  obtain ⟨C, hC, hb⟩ := cyclo_prime_ideal_theorem K p 1 zero_lt_one
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + C / Real.log 2, by positivity, ?_⟩
  intro X hX ξ hξ
  have h1 := (abs_le.1 (hb X hX)).2
  rw [Real.rpow_one] at h1
  have hlog : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have hdiv : C * (X : ℝ) / Real.log (X : ℝ) ≤ (C / Real.log 2) * (X : ℝ) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) h₂ hlog
  calc ‖∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I‖
      ≤ ∑ I ∈ idealBall K X, ‖(vm I : ℂ) * ξ I‖ := norm_sum_le _ _
    _ ≤ ∑ I ∈ idealBall K X, vm I := by
      refine Finset.sum_le_sum fun I _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vm_nonneg I)]
      exact mul_le_of_le_one_right (vm_nonneg I) (hξ I)
    _ ≤ _ := by linarith only [h1, hdiv]

variable {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]

private lemma primitive_sum_difference (r : RealRay K) (X : ℕ) :
    ‖(∑ I ∈ idealBall K X, (vm I : ℂ) * r.ξ I) -
      ∑ I ∈ idealBall K X, (vm I : ℂ) * r.primitive.ξ I‖ ≤
    2 * ∑ I ∈ (idealBall K X).filter (fun I => ¬ IsCoprime I (spanI r.d)), vm I := by
  rw [← Finset.sum_sub_distrib, Finset.sum_filter, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => ?_)
  by_cases h : IsCoprime I (spanI r.d)
  · simp [h, r.eq_primitive I h]
  rw [ite_eq_left h, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (vm_nonneg I), mul_comm 2]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (vm_nonneg I)
  linarith only [r.norm_le_one I, r.primitive.norm_le_one I]

private lemma primitive_line_ready {δ C : ℝ} {M : ℕ} (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (r : RealRay K) (hr : r.Primitive) :
    LineReady δ (C * r.size ^ (M + 1)) r.ξ := by
  have hC0 := zero_lt_one.trans_le hC
  have hpow : r.size ^ M ≤ r.size ^ (M + 1) :=
    pow_le_pow_right₀ r.one_le_size (Nat.le_succ M)
  have hle : r.size ≤ C * r.size ^ (M + 1) := by
    have h : r.size ≤ r.size ^ (M + 1) := by
      simpa only [pow_one] using pow_le_pow_right₀ r.one_le_size
        (Nat.succ_le_succ (Nat.zero_le M))
    exact h.trans (le_mul_of_one_le_left (r.size_pos.le.trans h) hC)
  refine ⟨r.size_pow hC, r.norm_le_one, ?_, Or.inr ⟨r, hr, hle, rfl⟩⟩
  intro N hN
  exact (r.dirBound hray N hN).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC0.le) (by positivity))

private lemma mode_reduction {δ C B E D : ℝ} {M X : ℕ}
    (hC : 1 ≤ C) (hray : RayBound K δ C M) (hB : 0 < B) (hE : 0 < E)
    (hbad : ∀ d : 𝓞 K, d ≠ 0 →
      (∑ I ∈ (idealBall K X).filter (fun I => ¬ IsCoprime I (spanI d)), vm I) ≤
        E * nrm d * X / (Real.log (X : ℝ)) ^ B)
    (hL : C ≤ Real.log (X : ℝ)) (hD : 1 ≤ D) (hD' : D ≤ (Real.log (X : ℝ)) ^ B)
    (ξ : Ideal (𝓞 K) →*₀ ℂ) (hξ : ∀ I, ‖ξ I‖ ≤ 1) (hb : DirBound ξ δ D)
    (hsq : ModeSquare ξ δ D) :
    ∃ T ψ, LineReady (K := K) δ T ψ ∧
      T ≤ (Real.log (X : ℝ)) ^ (1 + B * ((M : ℝ) + 1)) ∧
      ‖(∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I) -
        ∑ I ∈ idealBall K X, (vm I : ℂ) * ψ I‖ ≤
      (2 * E) * D * X / (Real.log (X : ℝ)) ^ B := by
  have hL1 := hC.trans hL
  have hL0 := zero_lt_one.trans_le hL1
  have hD0 := zero_lt_one.trans_le hD
  rcases hsq with hsec | ⟨d, hd, hsize, χ, hχ, hχ₂, heval⟩
  · refine ⟨D, ξ, ⟨hD, hξ, hb, Or.inl hsec⟩, hD'.trans ?_, ?_⟩
    · apply Real.rpow_le_rpow_of_exponent_le hL1
      nlinarith only [mul_nonneg hB.le (Nat.cast_nonneg (α := ℝ) M)]
    · rw [sub_self, norm_zero]
      positivity
  obtain ⟨r, hr, rfl⟩ := RealRay.of_eval hd χ hχ hχ₂ heval
  have hrD : r.size ≤ D := hr.trans_le hsize
  have hrL := r.size_primitive_le.trans (hrD.trans hD')
  refine ⟨_, _, primitive_line_ready hC hray r.primitive r.primitive_isPrimitive, ?_, ?_⟩
  · rw [Real.rpow_add hL0, Real.rpow_one,
      show (M : ℝ) + 1 = ((M + 1 : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_mul_natCast hL0.le]
    exact mul_le_mul hL (pow_le_pow_left₀ r.primitive.size_pos.le hrL _) (pow_nonneg r.primitive.size_pos.le _) hL0.le
  · refine (primitive_sum_difference r X).trans ?_
    refine (mul_le_mul_of_nonneg_left (hbad r.d r.hd) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    calc 2 * (E * nrm r.d * X / (Real.log (X : ℝ)) ^ B)
        = 2 * E * r.size * X / (Real.log (X : ℝ)) ^ B := by unfold RealRay.size; ring
      _ ≤ _ := by gcongr

/-- Uniform Siegel-Walfisz bound for all nonprincipal modes. The parameter D
bounds the sums up to a cutoff for a mode and its square, or the modulus of a
quadratic mode. The dependence on D in the conclusion is linear. -/
theorem cyclo_siegel_walfisz_psi (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p ^ 2} ℚ K]
    {δ C : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) : SWEstimate K δ := by
  intro B hB
  obtain ⟨V, hV, hu⟩ := uniform_vm_bound K p
  obtain ⟨E, hE, hbad⟩ := not_coprime_error K B hB
  obtain ⟨U, hU, hmain⟩ := cyclo_sw_of_riesz K p (LineReady δ)
    (fun _ _ h => h.norm_le) (qLogRiesz_analyticAt K p hδ hδ' hC hray)
    (qLogRiesz_bound K p hδ hδ' hC hray)
    (1 + B * ((M : ℝ) + 1)) B (by positivity) hB
  have hC0 := zero_lt_one.trans_le hC
  let A := max (V * C ^ B) (U + 2 * E)
  refine ⟨A, (show 0 < V * C ^ B by positivity).trans_le (le_max_left _ _), ?_⟩
  intro X hX D hD ξ hξ hb hsq
  have hD0 := zero_lt_one.trans_le hD
  have hL : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < X from hX))
  by_cases hsmall : C ≤ Real.log (X : ℝ) ∧ D ≤ (Real.log (X : ℝ)) ^ B
  · obtain ⟨T, ψ, hψ, hT, hdiff⟩ := mode_reduction hC hray hB hE
      (hbad X hX) hsmall.1 hD hsmall.2 ξ hξ hb hsq
    have hψsum := hmain X hX T ψ hψ hψ.one_le hT
    have htri := norm_add_le
      ((∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I) - ∑ I ∈ idealBall K X, (vm I : ℂ) * ψ I)
      (∑ I ∈ idealBall K X, (vm I : ℂ) * ψ I)
    rw [sub_add_cancel] at htri
    have hum := hψsum.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hU.le hD) (Nat.cast_nonneg X))
      (Real.rpow_pos_of_pos hL B).le)
    refine (htri.trans (add_le_add hdiff hum)).trans ?_
    calc 2 * E * D * X / (Real.log (X : ℝ)) ^ B + U * D * X / (Real.log (X : ℝ)) ^ B
        = (U + 2 * E) * D * X / (Real.log (X : ℝ)) ^ B := by ring
      _ ≤ A * D * X / (Real.log (X : ℝ)) ^ B := by
        have : U + 2 * E ≤ A := le_max_right _ _
        gcongr
  have hsize : (Real.log (X : ℝ)) ^ B ≤ C ^ B * D := by
    rcases not_and_or.mp hsmall with hL' | hD'
    · exact (Real.rpow_le_rpow hL.le (le_of_not_ge hL') hB.le).trans
        (le_mul_of_one_le_right (by positivity) hD)
    · exact (le_of_not_ge hD').trans
        (le_mul_of_one_le_left hD0.le (Real.one_le_rpow hC hB.le))
  refine (hu X hX ξ hξ).trans ?_
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hL B)]
  calc V * (X : ℝ) * (Real.log (X : ℝ)) ^ B
      ≤ V * X * (C ^ B * D) := mul_le_mul_of_nonneg_left hsize (by positivity)
    _ = V * C ^ B * D * X := by ring
    _ ≤ A * D * X := by
      have : V * C ^ B ≤ A := le_max_left _ _
      gcongr

end CMGoldNine
end
