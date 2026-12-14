import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.PositiveKernel

/-!
Boundary limits used to apply the Dirichlet-series positivity criterion.
The model term has a pole only at frequency zero. The two factors in the other
residues come from twice applying the Gamma functional equation.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace CesOsc.DirPositive

def modelExponent (u h : ℝ) : ℂ := 1 + (u : ℂ) * Complex.I + (h : ℂ)

theorem model_re (u h : ℝ) : (modelExponent u h).re = 1 + h := by
  simp [modelExponent]

theorem exponent_re (u h : ℝ) : (exponent u h).re = 5 / 2 + h := by
  simp [exponent, rho]
  ring

theorem tends_model (u : ℝ) :
    Tendsto (fun h : ℝ => (h : ℂ) * riemannZeta (modelExponent u h))
      (𝓝[>] 0) (𝓝 (if u = 0 then 1 else 0)) := by
  have ht : Tendsto (modelExponent u) (𝓝[>] 0) (𝓝 (1 + (u : ℂ) * Complex.I)) := by
    simpa only [add_zero] using!
      (tendsto_const_nhds (x := 1 + (u : ℂ) * Complex.I)).add tends_cast
  split_ifs with hu
  · subst u
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at ht
    have hp : Tendsto (modelExponent 0) (𝓝[>] 0) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨ht, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with h hh
      change modelExponent 0 h ≠ 1
      intro eq
      have hz := congrArg Complex.re eq
      rw [model_re, Complex.one_re] at hz
      exact (show (0 : ℝ) < h from hh).ne' (by linarith)
    apply (riemannZeta_residue_one.comp hp).congr'
    exact Eventually.of_forall fun h => by simp [modelExponent]
  · have hn : 1 + (u : ℂ) * Complex.I ≠ 1 := by
      intro eq
      have him := congrArg Complex.im eq
      exact hu (by simpa using him)
    simpa only [zero_mul] using!
      tends_cast.mul ((differentiableAt_riemannZeta hn).continuousAt.tendsto.comp ht)

def gap (s : ℝ) (n : ℕ) : ℝ := 2 / 25 * (n : ℝ) ^ ((3 : ℝ) / 2) - s * err n

theorem gap_zero (s : ℝ) : gap s 0 = 0 := by
  simp [gap, err, Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)]

theorem gap_term (s u h : ℝ) (hh : 0 < h) (n : ℕ) :
    (gap s n : ℂ) / (n : ℂ) ^ exponent u h =
      (2 / 25 : ℂ) * (1 / (n : ℂ) ^ modelExponent u h) -
        (s : ℂ) * ((err n : ℂ) / (n : ℂ) ^ exponent u h) := by
  have hz : 1 < (modelExponent u h).re := by rw [model_re]; linarith
  by_cases hn : n = 0
  · subst n
    simp [gap_zero, err, Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hz)]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have he : modelExponent u h = exponent u h - ((↑((3 : ℝ) / 2)) : ℂ) := by
    unfold modelExponent exponent rho
    push_cast
    ring
  unfold gap
  rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast, sub_div,
    mul_div_assoc, mul_div_assoc, he, Complex.cpow_sub _ _ hn', one_div, inv_div]
  norm_num

theorem gap_sum (s u h : ℝ) (hh : 0 < h)
    (he : Summable fun n : ℕ => (err n : ℂ) / (n : ℂ) ^ exponent u h) :
    Summable (fun n : ℕ => (gap s n : ℂ) / (n : ℂ) ^ exponent u h) ∧
      dir (gap s) (exponent u h) =
        (2 / 25 : ℂ) * riemannZeta (modelExponent u h) - (s : ℂ) * dir err (exponent u h) := by
  have hz : 1 < (modelExponent u h).re := by rw [model_re]; linarith
  have hm := (Complex.summable_one_div_nat_cpow.mpr hz).mul_left (2 / 25 : ℂ)
  have hn := he.mul_left (s : ℂ)
  unfold dir
  simp only [gap_term s u h hh]
  refine ⟨hm.sub hn, ?_⟩
  rw [hm.tsum_sub hn, tsum_mul_left, tsum_mul_left, zeta_eq_tsum_one_div_nat_cpow hz]

theorem tends_exp (u : ℝ) :
    Tendsto (exponent u) (𝓝[>] 0) (𝓝 (rho u + 2)) := by
  simpa only [add_zero] using!
    ((tendsto_const_nhds (x := rho u)).add tends_cast).add (tendsto_const_nhds (x := (2 : ℂ)))

theorem gamma_quotient (u : ℝ) :
    (-2 * Complex.Gamma (rho u) * (mult u : ℂ)) / Complex.Gamma (rho u + 2) =
      -2 * (mult u : ℂ) / (rho u * (rho u + 1)) := by
  have hpos : 0 < (rho u).re := by norm_num [rho]
  have h₀ : rho u ≠ 0 := by
    intro h
    simp [h] at hpos
  have h₁ : rho u + 1 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hr
    linarith
  have hΓ := Complex.Gamma_ne_zero_of_re_pos hpos
  rw [show rho u + 2 = rho u + 1 + 1 by ring, Complex.Gamma_add_one _ h₁,
    Complex.Gamma_add_one _ h₀]
  field_simp

theorem tends_err_of_mell (u : ℝ) {tail : ℂ → ℂ}
    (ht : ContinuousAt tail (rho u + 2))
    (hr : Tendsto (fun h : ℝ => (h : ℂ) * mell01 U (exponent u h))
      (𝓝[>] 0) (𝓝 (-2 * Complex.Gamma (rho u) * (mult u : ℂ))))
    (hm : ∀ h : ℝ, 0 < h → mell01 U (exponent u h) + tail (exponent u h) =
      Complex.Gamma (exponent u h) * dir err (exponent u h)) :
    Tendsto (fun h : ℝ => (h : ℂ) * dir err (exponent u h)) (𝓝[>] 0)
      (𝓝 (-2 * (mult u : ℂ) / (rho u * (rho u + 1)))) := by
  have hz : 0 < (rho u + 2).re := by norm_num [rho]
  have hc : ContinuousAt Complex.Gamma (rho u + 2) := by
    apply Complex.continuousAt_Gamma
    intro n e
    rw [e, Complex.neg_re, Complex.natCast_re] at hz
    have hnn : 0 ≤ (n : ℝ) := by positivity
    linarith
  have hg := hc.tendsto.comp (tends_exp u)
  have hΓ := Complex.Gamma_ne_zero_of_re_pos hz
  have ht' := tends_cast.mul (ht.tendsto.comp (tends_exp u))
  rw [zero_mul] at ht'
  have hlim := (hr.add ht').div hg hΓ
  rw [add_zero, gamma_quotient] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin, hg.eventually_ne hΓ] with h hh hne
  change Complex.Gamma (exponent u h) ≠ 0 at hne
  change ((h : ℂ) * mell01 U (exponent u h) + h * tail (exponent u h)) /
    Complex.Gamma (exponent u h) = _
  rw [← mul_add, hm h hh]
  field_simp

theorem of_dir_err {s : ℝ} (hs : hyp s) (h0 : mult 0 = 0)
    (hsum : ∀ h : ℝ, 0 < h → ∀ u : ℝ,
      Summable (fun n : ℕ => (err n : ℂ) / (n : ℂ) ^ exponent u h))
    (hl : ∀ u : ℝ, Tendsto (fun h : ℝ => (h : ℂ) * dir err (exponent u h)) (𝓝[>] 0)
      (𝓝 (-2 * (mult u : ℂ) / (rho u * (rho u + 1))))) : Positive (A s) := by
  refine positive_of_eventual (gap_zero s) ?_ ?_ ?_
  · filter_upwards [hs.2] with n hn using sub_nonneg.mpr hn
  · exact fun h hh u => (gap_sum s u h hh (hsum h hh u)).1
  · intro u
    have ht := ((tends_model u).const_mul (2 / 25 : ℂ)).sub ((hl u).const_mul (s : ℂ))
    have hv : (2 / 25 : ℂ) * (if u = 0 then 1 else 0) -
        s * (-2 * (mult u : ℂ) / (rho u * (rho u + 1))) = A s u := by
      by_cases hu : u = 0
      · simp [hu, A, h0]
      · simp only [A, ite_eq_right hu]
        ring
    rw [hv] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [(gap_sum s u h hh (hsum h hh u)).2]
    ring

end CesOsc.DirPositive
