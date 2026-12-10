import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.Projection
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.MainTermAux8

/-!
Family MAIN TERM: the singular series Dirichlet series `D_q` (paper Section 2.2, Proposition 2.1,
Lemma 2.2) and the sum over conductors at the end of the proof of (3.12). No GRH.
-/

namespace GouB2

/-- Paper (2.11): `D_q(z) = Σ_h K_q(h) (h/q)^(-z)` for `Re z > 1`.
Proof: local identity `(1 - p^(-z)) Σ_v σ_p(p^v) p^(-vz) = F_p(z)`, Euler product for the
multiplicative function `h ↦ S_q(h)/S_q(1)` (the prime 2 apart when `q` is odd), and expansion of
`Π_{p ∣ q} (1 - p^(z-1))` over squarefree divisors (Ramanujan sum). -/
theorem Dq_dirichlet_series (q : ℕ) (hq : 0 < q) (z : ℂ) (hz : 1 < z.re) :
    HasSum (fun h : ℕ => ((Kq q h : ℝ) : ℂ) * ((h : ℂ) / (q : ℂ)) ^ (-z)) (Dq q z) :=
  (mt_Dq_series q hq z hz).1

/-- Mellin inversion for `F(x) = x wt(x)`: `(1/2πi) ∫_{(c)} Γ(1+z) Efun(1+z) x^(-z) dz = F(x)`.
Proof: for each `ξ`, `Γ(1+z) c^(-1-z)` is the Mellin transform of `x exp(-c x)` (Mathlib
`Complex.integral_cpow_mul_exp_neg_mul_Ioi`, `mellin_inversion`); then integrate over `ξ` (Fubini). -/
theorem Fw_mellin_inversion (c : ℝ) (hc : 0 < c) (x : ℝ) (hx : 0 < x) :
    (1 / (2 * (Real.pi : ℂ))) * ∫ w : ℝ, (x : ℂ) ^ (-((c : ℂ) + (w : ℂ) * Complex.I)) *
      (Complex.Gamma (1 + ((c : ℂ) + (w : ℂ) * Complex.I)) *
        Efun (1 + ((c : ℂ) + (w : ℂ) * Complex.I))) = Fw x := by
  have hmel : ∀ y : ℝ, mellin Fw ((c : ℂ) + (y : ℂ) * Complex.I) =
      Complex.Gamma (1 + ((c : ℂ) + (y : ℂ) * Complex.I)) *
        Efun (1 + ((c : ℂ) + (y : ℂ) * Complex.I)) := by
    intro y
    rw [mt_mellin_Fw, add_comm _ (1 : ℂ)]
    exact mt_mellin_wt (by simp; linarith)
  have hconv : MellinConvergent Fw c := by
    rw [mt_Fw_eq]
    exact MellinConvergent.cpow_smul.mpr (mt_mellinConv_wt (by simp; linarith))
  have hvert : Complex.VerticalIntegrable (mellin Fw) c := by
    obtain ⟨K, hK, hGE⟩ := mt_GE_bound (1 + c) (1 + c) (by linarith)
    unfold Complex.VerticalIntegrable
    have hcont : Continuous (fun y : ℝ => mellin Fw ((c : ℂ) + (y : ℂ) * Complex.I)) := by
      simp_rw [mt_mellin_Fw]
      refine continuous_iff_continuousAt.mpr (fun y => ?_)
      have hd := mt_mellin_wt_diff (s := (c : ℂ) + (y : ℂ) * Complex.I + 1) (by simp; linarith)
      exact hd.continuousAt.comp (f := fun y : ℝ => (c : ℂ) + (y : ℂ) * Complex.I + 1)
        (by fun_prop)
    refine (integrable_inv_one_add_sq.const_mul K).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [hmel]
    have hre : (1 + ((c : ℂ) + (y : ℂ) * Complex.I)).re = 1 + c := by simp
    have him : (1 + ((c : ℂ) + (y : ℂ) * Complex.I)).im = y := by simp
    refine (hGE _ (by rw [hre]) (by rw [hre])).trans ?_
    rw [him, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    have hy := abs_nonneg y
    apply inv_anti₀ (by positivity)
    nlinarith [sq_abs y]
  have hfx : ContinuousAt Fw x := mt_continuous_Fw.continuousAt
  have key := mellinInv_mellin_eq c Fw hx hconv hvert hfx
  rw [← key]
  unfold mellinInv
  rw [Complex.real_smul]
  push_cast
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul]
  rw [hmel]

/-- Lemma 2.2 for `D_q`: the integral `Iq` on `Re z = 2η` equals the coefficient sum
`Σ_h K_q(h) F(h/N)`, minus the residue `N Efun(2)` at `z = 1` when `q = 1` (for `q > 1` the finite
Euler factors cancel the pole). Proof: `vertical_shift_pole` with `G(z) = (z-1) ζ(z) × (rest)` from
`Re z = 2η` to `Re z = 3/2`, then `Dq_dirichlet_series` and `Fw_mellin_inversion` termwise. -/
theorem Iq_eq_series (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) (q N : ℕ) (hq : 0 < q) (hN : 0 < N) :
    HasSum (fun h : ℕ => ((Kq q h : ℝ) : ℂ) * Fw ((h : ℝ) / (N : ℝ)))
      (Iq η q N + if q = 1 then (N : ℂ) * Efun 2 else 0) := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  obtain ⟨C, hC⟩ := mtPhi_bound η hη hη' q N hq hN
  have hshift := vertical_shift_pole (mtPhi q N) 1 (2 * η) 3 C (by simp; linarith)
    (by simp) (fun z h1 _ => mtPhi_diff q N hq hN (by linarith))
    (fun z h1 h2 => hC z h1 h2)
  have hright_eq : (fun y : ℝ => mtPhi q N (((3 : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
      (((3 : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1)) = fun y => ∑' h, mtF q N h y := by
    funext y
    have hz1 : mtL y ≠ 1 := fun e => by
      have := congrArg Complex.re e
      rw [mtL_re] at this
      norm_num at this
    rw [(mtF_hasSum q N hq y).tsum_eq]
    show mtPhi q N (mtL y) / (mtL y - 1) = _
    rw [mtPhi_div q N hz1 (by rw [mtL_re]; norm_num), mtB,
      mt_mellin_wt (by rw [Complex.add_re, mtL_re]; norm_num)]
    ring
  have hfun : (fun y : ℝ => mtPhi q N (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
      (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1)) = fun w : ℝ => (N : ℂ) ^ (zl η w) *
        (q : ℂ) ^ (-(zl η w)) * Dq q (zl η w) *
        (Complex.Gamma (1 + zl η w) * Efun (1 + zl η w)) := by
    funext y
    have hre : (zl η y).re = 2 * η := by simp [zl]
    have hz1 : zl η y ≠ 1 := fun e => by
      have := congrArg Complex.re e
      rw [hre, Complex.one_re] at this
      linarith
    have hre' : -1 < (zl η y).re := by rw [hre]; linarith
    exact mtPhi_div q N hz1 hre'
  have hleft : (∫ y : ℝ, mtPhi q N (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
      (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1)) = 2 * (Real.pi : ℂ) * Iq η q N := by
    rw [hfun, Iq, ← mul_assoc, mul_one_div_cancel hpi, one_mul]
  have hsumint := MeasureTheory.hasSum_integral_of_summable_integral_norm (fun h => mtF_int q N h hq hN)
    (mtF_sum_int q N hq)
  have hterm : ∀ h : ℕ, ∫ y, mtF q N h y =
      2 * (Real.pi : ℂ) * (((Kq q h : ℝ) : ℂ) * Fw ((h : ℝ) / (N : ℝ))) := by
    intro h
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · subst h0
      simp [mtF_zero, Fw]
    · have hx : 0 < (h : ℝ) / (N : ℝ) := by positivity
      have hinv := Fw_mellin_inversion 3 (by norm_num) _ hx
      have e : (fun y => mtF q N h y) = fun y : ℝ => ((Kq q h : ℝ) : ℂ) *
          (((((h : ℝ) / (N : ℝ) : ℝ)) : ℂ) ^ (-(((3 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
          (Complex.Gamma (1 + (((3 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
            Efun (1 + (((3 : ℝ) : ℂ) + (y : ℂ) * Complex.I)))) := by
        funext y
        rw [mtF_eq q N h hq hN y]
        unfold mtL
        ring
      rw [e, MeasureTheory.integral_const_mul, ← hinv,
        mul_left_comm (2 * (Real.pi : ℂ)) ((Kq q h : ℝ) : ℂ), ← mul_assoc (2 * (Real.pi : ℂ)),
        mul_one_div_cancel hpi, one_mul]
  have hs2 : HasSum (fun h : ℕ => 2 * (Real.pi : ℂ) * (((Kq q h : ℝ) : ℂ) * Fw ((h : ℝ) / (N : ℝ))))
      (∫ y, ∑' h, mtF q N h y) := by
    rw [show (fun h : ℕ => 2 * (Real.pi : ℂ) * (((Kq q h : ℝ) : ℂ) * Fw ((h : ℝ) / (N : ℝ)))) =
      fun h : ℕ => ∫ y, mtF q N h y from funext fun h => (hterm h).symm]
    exact hsumint
  have hs3 := hs2.mul_left (1 / (2 * (Real.pi : ℂ)))
  have hval : 1 / (2 * (Real.pi : ℂ)) * ∫ y, ∑' h, mtF q N h y =
      Iq η q N + if q = 1 then (N : ℂ) * Efun 2 else 0 := by
    rw [← mtPhi_one q N hq, ← hright_eq]
    rw [hleft] at hshift
    rw [show (∫ y : ℝ, mtPhi q N (((3 : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
        (((3 : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1)) =
        2 * (Real.pi : ℂ) * (Iq η q N + mtPhi q N 1) by linear_combination hshift]
    field_simp
  rw [hval] at hs3
  convert hs3 using 1
  funext h
  field_simp

/-- End of the proof of (3.12), with (1.9): the sum over all conductors `q ∣ N` of `φ*(q) Iq` is
`φ(N) S(N) - N Efun(2)` for even `N`. Proof: sum `Iq_eq_series` over `q ∣ N`, exchange with the
`h`-sum, apply `projection` (paper (2.12)); only `h = N` survives since `F(k) = k wt(k) = [k = 1]`. -/
theorem conductor_main (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) (N : ℕ) (hN : 0 < N) (hE : Even N) :
    ∑ q ∈ N.divisors, ((phiStar q : ℕ) : ℂ) * Iq η q N =
      ((Nat.totient N : ℕ) : ℂ) * ((SS N : ℝ) : ℂ) - (N : ℂ) * Efun 2 := by
  classical
  have hs : ∀ q ∈ N.divisors, HasSum (fun h : ℕ => ((phiStar q : ℕ) : ℂ) *
      (((Kq q h : ℝ) : ℂ) * Fw ((h : ℝ) / (N : ℝ))))
      (((phiStar q : ℕ) : ℂ) * (Iq η q N + if q = 1 then (N : ℂ) * Efun 2 else 0)) := by
    intro q hq
    have hq0 : 0 < q := Nat.pos_of_mem_divisors hq
    exact (Iq_eq_series η hη hη' q N hq0 hN).mul_left _
  have hsum : HasSum (fun h : ℕ => ∑ q ∈ N.divisors, ((phiStar q : ℕ) : ℂ) *
      (((Kq q h : ℝ) : ℂ) * Fw ((h : ℝ) / (N : ℝ))))
      (∑ q ∈ N.divisors, ((phiStar q : ℕ) : ℂ) *
        (Iq η q N + if q = 1 then (N : ℂ) * Efun 2 else 0)) := hasSum_sum hs
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hfun : (fun h : ℕ => ∑ q ∈ N.divisors, ((phiStar q : ℕ) : ℂ) *
      (((Kq q h : ℝ) : ℂ) * Fw ((h : ℝ) / (N : ℝ)))) =
      fun h => if h = N then ((((Nat.totient N : ℝ) * SS N : ℝ)) : ℂ) else 0 := by
    funext h
    have e1 : ∑ q ∈ N.divisors, ((phiStar q : ℕ) : ℂ) * (((Kq q h : ℝ) : ℂ) *
        Fw ((h : ℝ) / (N : ℝ))) =
        (((∑ q ∈ N.divisors, (phiStar q : ℝ) * Kq q h : ℝ)) : ℂ) * Fw ((h : ℝ) / (N : ℝ)) := by
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun q _ => by ring)
    rw [e1]
    rcases Nat.eq_zero_or_pos h with h0 | hh
    · subst h0
      have hne : (0 : ℕ) ≠ N := hN.ne
      simp [Fw, hne]
    · rw [projection N h hN hh]
      by_cases hd : N ∣ h ∧ Even h
      · rw [if_pos hd]
        obtain ⟨k, hk⟩ := hd.1
        have hx : (h : ℝ) / (N : ℝ) = (k : ℝ) := by
          rw [hk]; push_cast; field_simp
        rw [hx]
        have hw := wt_props_aux.1 k
        by_cases hk1 : k = 1
        · subst hk1
          have hhN : h = N := by rw [hk, mul_one]
          have hw1 : wt 1 = 1 := by simpa using hw
          rw [if_pos hhN, hhN]
          simp [Fw, hw1]
        · have hhN : h ≠ N := by
            intro e
            apply hk1
            have : N * k = N * 1 := by rw [← hk, e, mul_one]
            exact Nat.eq_of_mul_eq_mul_left hN this
          rw [if_neg hhN]
          simp [Fw, hw, hk1]
      · rw [if_neg hd]
        have hhN : h ≠ N := by
          intro e
          exact hd ⟨e ▸ dvd_refl N, e ▸ hE⟩
        rw [if_neg hhN]
        simp
  rw [hfun] at hsum
  have hite : HasSum (fun h : ℕ => if h = N then ((((Nat.totient N : ℝ) * SS N : ℝ)) : ℂ) else 0)
      ((((Nat.totient N : ℝ) * SS N : ℝ)) : ℂ) := hasSum_ite_eq N _
  have h2 := hsum.unique hite
  have hp1 : phiStar 1 = 1 := by simp [phiStar]
  have h1mem : (1 : ℕ) ∈ N.divisors := Nat.one_mem_divisors.mpr hN.ne'
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    h1mem, if_true, hp1] at h2
  push_cast at h2 ⊢
  linear_combination h2

/-- The subtracted `q = 1` integral is small (last line of the proof of (3.12)): `|Iq η 1 N| ≪ N^(2η)`.
Proof: absolute value under the integral; `zeta_poly_bound` and the exponential decay of
`Γ(1+z) Efun(1+z)` on the line. -/
theorem I1_bound (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ‖Iq η 1 N‖ ≤ C * (N : ℝ) ^ (2 * η) := by
  obtain ⟨K, hK, hGE⟩ := mt_GE_bound (1 + 2 * η) (9 / 2) (by linarith)
  obtain ⟨CG, hCG, hGq⟩ := norm_Gq_le (2 * η) (by linarith) (by linarith)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * (1 + 1 / (2 * η)) * 25 * CG * K := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  refine ⟨M, hM0, fun N hN => ?_⟩
  have hN0 : 0 < N := hN
  have hzre : ∀ w : ℝ, (zl η w).re = 2 * η := fun w => by simp [zl]
  have hzim : ∀ w : ℝ, (zl η w).im = w := fun w => by simp [zl]
  have key : ∀ w : ℝ, ‖(N : ℂ) ^ (zl η w) * ((1 : ℕ) : ℂ) ^ (-(zl η w)) * Dq 1 (zl η w) *
      (Complex.Gamma (1 + zl η w) * Efun (1 + zl η w))‖ ≤
        (N : ℝ) ^ (2 * η) * M * (1 + w ^ 2)⁻¹ := by
    intro w
    have hone : ((1 : ℕ) : ℂ) ^ (-(zl η w)) = 1 := by simp
    have hD : Dq 1 (zl η w) = riemannZeta (zl η w) * Gq 1 (zl η w) := by
      simp [Dq, qfac]
    rw [hone, mul_one, hD, norm_mul, norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hN0,
      hzre]
    have hz := mt_zeta_line (2 * η) (by linarith) (by linarith) (zl η w) (hzre w)
    rw [hzim] at hz
    have hg := hGq 1 (zl η w) (hzre w)
    have h1re : (1 + zl η w).re = 1 + 2 * η := by simp [zl]
    have h1im : (1 + zl η w).im = w := by simp [zl]
    have he := hGE (1 + zl η w) (by rw [h1re]) (by rw [h1re]; linarith)
    rw [h1im] at he
    have hw := abs_nonneg w
    have hq : (5 + |w|) ^ 2 / (1 + |w|) ^ 4 ≤ 25 * (1 + w ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      have e1 : (5 + |w|) ^ 2 ≤ 25 * (1 + |w|) ^ 2 := by nlinarith
      have e2 : 1 + w ^ 2 ≤ (1 + |w|) ^ 2 := by nlinarith [sq_abs w]
      have e3 : 0 ≤ (1 + |w|) ^ 2 := by positivity
      calc (5 + |w|) ^ 2 * (1 + w ^ 2) ≤ (25 * (1 + |w|) ^ 2) * (1 + |w|) ^ 2 :=
            mul_le_mul e1 e2 (by positivity) (by positivity)
        _ = 25 * (1 + |w|) ^ 4 := by ring
    have hNp : 0 ≤ (N : ℝ) ^ (2 * η) := by positivity
    calc (N : ℝ) ^ (2 * η) * (‖riemannZeta (zl η w)‖ * ‖Gq 1 (zl η w)‖) *
          ‖Complex.Gamma (1 + zl η w) * Efun (1 + zl η w)‖
        ≤ (N : ℝ) ^ (2 * η) * ((2 * (1 + 1 / (2 * η)) * (5 + |w|) ^ 2) * CG) *
          (K / (1 + |w|) ^ 4) := by
          gcongr
      _ = (N : ℝ) ^ (2 * η) * (2 * (1 + 1 / (2 * η)) * CG * K) *
          ((5 + |w|) ^ 2 / (1 + |w|) ^ 4) := by ring
      _ ≤ (N : ℝ) ^ (2 * η) * (2 * (1 + 1 / (2 * η)) * CG * K) * (25 * (1 + w ^ 2)⁻¹) := by
          gcongr
      _ = (N : ℝ) ^ (2 * η) * M * (1 + w ^ 2)⁻¹ := by rw [hM]; ring
  have hint := MeasureTheory.norm_integral_le_of_norm_le
    (integrable_inv_one_add_sq.const_mul ((N : ℝ) ^ (2 * η) * M)) (Filter.Eventually.of_forall key)
  rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq] at hint
  unfold Iq
  rw [norm_mul]
  have hc : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  rw [hc]
  have hpi := Real.pi_pos
  calc 1 / (2 * Real.pi) * ‖∫ w : ℝ, (N : ℂ) ^ (zl η w) * ((1 : ℕ) : ℂ) ^ (-(zl η w)) *
        Dq 1 (zl η w) * (Complex.Gamma (1 + zl η w) * Efun (1 + zl η w))‖
      ≤ 1 / (2 * Real.pi) * ((N : ℝ) ^ (2 * η) * M * Real.pi) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = M / 2 * (N : ℝ) ^ (2 * η) := by field_simp
    _ ≤ M * (N : ℝ) ^ (2 * η) := by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end GouB2
