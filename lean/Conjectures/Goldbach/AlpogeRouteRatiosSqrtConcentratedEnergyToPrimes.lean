import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedParityEnergyIdentity
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedDirectMassBound.Assembly
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrimitiveInversion
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrincipalBudget.Conclusion
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchorFullBudget
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedZeroWindowBudget
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedKernelExterior
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
import Conjectures.Goldbach.AlpogeRouteRieszWeightedPrimePowerTail
import Conjectures.Goldbach.AlpogeRouteRieszEndpointWindowUpper

/-!
Assembly of `AlpogeRouteRatiosSqrtConcentratedEnergyToPrimes` from verified community modules
(building on Levent Alpoge's public formalization `GmDirichletZeroCount`, blob `e8e5b889`,
declarations `DirichletCountIdentity.mem_dirZeros_iff` and `GammaSolution.digamma_eq_gaussSum`,
and the locked Schoenfeld prime-counting reduction `RhSchoenfeldPsi`):
- `AlpogeRouteRatiosSqrtConcentratedParityEnergyIdentity` (identifies E with the full-plane
  truncated-zero concentrated Mellin integral)
- `AlpogeRouteRatiosSqrtConcentratedDirectMassBound.Assembly`,
  `AlpogeRouteRatiosSqrtConcentratedPrimitiveInversion`,
  `AlpogeRouteRatiosSqrtConcentratedPrincipalBudget.Conclusion`, and `RhSchoenfeldPsi`
  (actual spectrum mass bound with 33/1024 loss directly under the explicit GRH hypothesis)
- `AlpogeRouteRatiosSqrtConcentratedAnchorFullBudget` (full-plane anchor budget 1/2048 and
  shifted-pair integrability via `ConcAnchorBudget.per`)
- `AlpogeRouteRatiosSqrtConcentratedZeroWindowBudget` (interior box replacement 1/8192)
- `AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity` (Poisson identity giving the common
  pointwise envelope `(log (2q) / eta) * (16 + |y|)` for both full and truncated spectral sums)
- `AlpogeRouteRatiosSqrtConcentratedKernelExterior` (two exterior tail copies totaling at most
  `2 * 2^(-90) / eta^2 <= 1/32768`)
- `AlpogeRouteRieszWeightedPrimePowerTail` and `AlpogeRouteRieszEndpointWindowUpper`
  (prime-power and endpoint removal from `mass N > 1/8`)
-/

namespace ConcentratedEnergyToPrimes

open MeasureTheory Set Finset Complex Real ArithmeticFunction
open scoped BigOperators Classical

noncomputable section

private abbrev GRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
    0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2

private def point (u y : ℝ) : ℂ := ((1 / 2 + u : ℝ) : ℂ) + (y : ℂ) * Complex.I

private def G (z : ℂ) : ℂ := deriv Complex.Gamma z / Complex.Gamma z

private def P (q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1

private def M (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) : ℕ :=
  (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat

private def D (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  deriv χ.LFunction z / χ.LFunction z

private def K (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u y γ : ℝ) : ℂ :=
  (M q χ γ : ℂ) * ((point u y - point 0 γ)⁻¹ - (point (5 / 2) y - point 0 γ)⁻¹)

private def T (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η y : ℝ) : ℂ :=
  let a := P q χ
  let s := point η y
  let S := point (5 / 2) y
  (G ((S + a) / 2) - G ((s + a) / 2)) / 2 +
    ∑' γ : ℝ, if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R
      then K q χ η y γ else 0

private def sinc (x : ℝ) : ℝ :=
  if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))

private def w (x : ℝ) : ℂ := ((x ^ 64 * Real.exp (84 * (1 - x)) * (sinc x) ^ 2 : ℝ) : ℂ)

private def W (s t : ℂ) : ℂ :=
  Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) /
    Complex.Gamma (s + t + 1) * mellin w (s + t + 1)

private def prim (q : ℕ) [NeZero q] : Finset (DirichletCharacter ℂ q) :=
  Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)

private def H (q : ℕ) : ℝ := 80 * Real.log (2 * (q : ℝ)) + 440

private def U (q : ℕ) (η : ℝ) : ℝ := (2 : ℝ) ^ 40 * Real.sqrt (2 * (q : ℝ)) / η ^ 2

private def Rfun (q : ℕ) (η : ℝ) : ℝ := H q + U q η

private def Aenv (q : ℕ) (η x : ℝ) : ℝ := Real.log (2 * (q : ℝ)) / η * (16 + |x|)

private def extDom (q : ℕ) (η : ℝ) (p : ℝ × ℝ) : ℝ :=
  (q : ℝ) * Aenv q η p.1 * Aenv q η p.2 * ‖W (point η p.1) (point η p.2)‖

private def pairs (q : ℕ) [NeZero q] (α β : ℝ) (s t : ℂ) : ℂ :=
  ∑ χ ∈ prim q, χ (-1 : ZMod q) * D q χ (s + α) * D q (star χ) (t + β)

private def pairs0 (q : ℕ) [NeZero q] (s t : ℂ) : ℂ :=
  ∑ χ ∈ prim q, χ (-1 : ZMod q) * D q χ s * D q (star χ) t

private def full (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η y : ℝ) : ℂ :=
  D q χ (point η y) - D q χ (point (5 / 2) y)

private def Pmain (N : ℕ) : ℝ :=
  (Real.pi / 8) * (N : ℝ) / (N.totient : ℝ) *
    (∫ u : ℝ in Set.Ioi (0 : ℝ), u ^ 2 * (w u).re)

private def mass (N : ℕ) : ℝ :=
  (∑ m ∈ Finset.range (N + 1),
    (Real.sqrt (m : ℝ) * ArithmeticFunction.vonMangoldt m) *
    (Real.sqrt ((N - m : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt (N - m))) / (N : ℝ) ^ 2

private def phase (N : ℕ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (((Real.log (N : ℝ) * (p.1 + p.2) : ℝ) : ℂ) * Complex.I)

private def boxSet (q : ℕ) : Set (ℝ × ℝ) := {p | |p.1| ≤ H q ∧ |p.2| ≤ H q}

private def outSet (q : ℕ) : Set (ℝ × ℝ) := {p | H q < |p.1| ∨ H q < |p.2|}

private lemma point_re (u y : ℝ) : (point u y).re = 1 / 2 + u := by simp [point]

private lemma point_im (u y : ℝ) : (point u y).im = y := by simp [point]

private lemma boxSet_measurable (q : ℕ) : MeasurableSet (boxSet q) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | |p.1| ≤ H q} :=
    (isClosed_le (continuous_abs.comp continuous_fst) continuous_const).measurableSet
  have h2 : MeasurableSet {p : ℝ × ℝ | |p.2| ≤ H q} :=
    (isClosed_le (continuous_abs.comp continuous_snd) continuous_const).measurableSet
  exact h1.inter h2

private lemma boxSet_compl (q : ℕ) : (boxSet q)ᶜ = outSet q := by
  ext p
  simp only [Set.mem_compl_iff, boxSet, outSet, Set.mem_ofPred_eq, not_and_or, not_le]

private lemma norm_phase (N : ℕ) (p : ℝ × ℝ) : ‖phase N p‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

private lemma cpow_line_add {N : ℕ} (hN : 0 < N) (η : ℝ) (p : ℝ × ℝ) :
    (N : ℂ) ^ (point η p.1 + point η p.2) =
      (((N : ℝ) * (N : ℝ) ^ (2 * η) : ℝ) : ℂ) * phase N p := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Complex.cpow_def_of_ne_zero hNC]
  have hlog : Complex.log (N : ℂ) = ((Real.log (N : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hNR.le]
  have hst : point η p.1 + point η p.2 =
      ((1 + 2 * η : ℝ) : ℂ) + ((p.1 + p.2 : ℝ) : ℂ) * Complex.I := by
    unfold point
    push_cast
    ring
  rw [hlog, hst, mul_add, Complex.exp_add]
  have hre : Complex.exp (((Real.log (N : ℝ) : ℝ) : ℂ) * ((1 + 2 * η : ℝ) : ℂ)) =
      (((N : ℝ) * (N : ℝ) ^ (2 * η) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
    congr 1
    rw [← Real.rpow_def_of_pos hNR, Real.rpow_add hNR, Real.rpow_one]
  have him : Complex.exp (((Real.log (N : ℝ) : ℝ) : ℂ) * (((p.1 + p.2 : ℝ) : ℂ) * Complex.I)) =
      phase N p := by
    unfold phase
    congr 1
    push_cast
    ring
  rw [hre, him]

private lemma pairs_zero_zero (q : ℕ) [NeZero q] (s t : ℂ) :
    pairs q 0 0 s t = pairs0 q s t := by
  simp [pairs, pairs0]

private lemma point_shift (η y : ℝ) :
    point (5 / 2) y = point η y + ((5 / 2 - η : ℝ) : ℂ) := by
  unfold point
  push_cast
  ring

private lemma full_eq_actual_sub_anchor (q : ℕ) [NeZero q] (η : ℝ) (p : ℝ × ℝ) :
    (∑ χ ∈ prim q, χ (-1 : ZMod q) * full q χ η p.1 * full q (star χ) η p.2) =
      pairs0 q (point η p.1) (point η p.2) -
        (pairs q (5 / 2 - η) 0 (point η p.1) (point η p.2) +
          pairs q 0 (5 / 2 - η) (point η p.1) (point η p.2) -
          pairs q (5 / 2 - η) (5 / 2 - η) (point η p.1) (point η p.2)) := by
  unfold pairs0 pairs full
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [point_shift η p.1, point_shift η p.2]
  simp only [Complex.ofReal_zero, add_zero]
  ring

private lemma H_nonneg (q : ℕ) : 0 ≤ H q := by
  unfold H
  by_cases hq : q = 0
  · subst hq
    simp
  · have hq1 : (1 : ℝ) ≤ 2 * (q : ℝ) := by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
      linarith
    have hl : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg hq1
    linarith

private lemma Rfun_nonneg (q : ℕ) {η : ℝ} (hη : 0 < η) : 0 ≤ Rfun q η := by
  unfold Rfun U
  have hH := H_nonneg q
  positivity

private lemma rh_of_grh (hGRH : GRH) :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hs1 hz
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  · have hlt : s.re < 1 := lt_of_not_ge h1
    have hL : (1 : DirichletCharacter ℂ 1).LFunction s = 0 := by
      rwa [DirichletCharacter.LFunction_modOne_eq]
    have hhalf := hGRH 1 1 s (by linarith) hlt hL
    linarith

private lemma actual_mass_bound (hGRH : GRH) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    {N : ℕ} (hN : 4000000000000000000 ≤ N) (hEven : Even N) :
    Pmain N +
      (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
        if hq : q = 0 then 0 else
          ∫ p : ℝ × ℝ,
            (N : ℂ) ^ (point η p.1 + point η p.2) *
              W (point η p.1) (point η p.2) *
              @pairs0 q ⟨hq⟩ (point η p.1) (point η p.2)).re /
        ((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2) -
      (33 / 1024) ≤ mass N := by
  have hPrinc := ConcentratedBudget.conclusion
    (Conjectures.Goldbach.RhSchoenfeldPsi (rh_of_grh hGRH))
  exact ConcDirectMass.assemble
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrimitiveInversion
    hPrinc hGRH η hη hη1 N hN hEven

private lemma term_bound {η y γ : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 16) (m : ℕ) :
    ‖(m : ℂ) * ((point η y - point 0 γ)⁻¹ - (point (5 / 2) y - point 0 γ)⁻¹)‖ ≤
      ((5 / 2 : ℝ) / η) * ((m : ℝ) * (5 / 2) / ((5 / 2) ^ 2 + (y - γ) ^ 2)) := by
  let a := point η y - point 0 γ
  let b := point (5 / 2) y - point 0 γ
  have hsq (v : ℝ) : ‖point v y - point 0 γ‖ ^ 2 = v ^ 2 + (y - γ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, point_re, point_im, add_zero]
    ring
  have ha : ‖a‖ ^ 2 = η ^ 2 + (y - γ) ^ 2 := hsq η
  have hb : ‖b‖ ^ 2 = (5 / 2) ^ 2 + (y - γ) ^ 2 := hsq (5 / 2)
  have hposA : 0 < ‖a‖ := by
    by_contra! h
    have hz := le_antisymm h (norm_nonneg a)
    rw [hz] at ha
    nlinarith only [ha, sq_pos_of_pos hη, sq_nonneg (y - γ)]
  have hposB : 0 < ‖b‖ := by
    by_contra! h
    have hz := le_antisymm h (norm_nonneg b)
    rw [hz] at hb
    nlinarith only [hb, sq_nonneg (y - γ)]
  have hcmp : η * ‖b‖ ≤ (5 / 2) * ‖a‖ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    rw [mul_pow, mul_pow, ha, hb]
    have hηsq : η ^ 2 ≤ (5 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hη.le (by linarith) 2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hηsq) (sq_nonneg (y - γ))]
  have hden : (η / (5 / 2)) * ((5 / 2) ^ 2 + (y - γ) ^ 2) ≤ ‖a‖ * ‖b‖ := by
    have hs : (η / (5 / 2)) * ‖b‖ ≤ ‖a‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 5 / 2)]
      simpa only [mul_comm] using hcmp
    rw [← hb]
    simpa only [sq, mul_assoc] using mul_le_mul_of_nonneg_right hs (norm_nonneg b)
  have hab : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by
    field_simp [norm_pos_iff.mp hposA, norm_pos_iff.mp hposB]
  have hba : b - a = ((5 / 2 - η : ℝ) : ℂ) := by
    dsimp [a, b, point]
    push_cast
    ring
  change ‖(m : ℂ) * (a⁻¹ - b⁻¹)‖ ≤ _
  rw [norm_mul, Complex.norm_natCast, hab, norm_div, hba, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 5 / 2 - η), norm_mul]
  calc
    _ ≤ (m : ℝ) * ((5 / 2) / (‖a‖ * ‖b‖)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by positivity))
        (Nat.cast_nonneg m)
    _ ≤ (m : ℝ) * ((5 / 2) / ((η / (5 / 2)) * ((5 / 2) ^ 2 + (y - γ) ^ 2))) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)
        (Nat.cast_nonneg m)
    _ = _ := by
      have hR : 0 < (5 / 2 : ℝ) ^ 2 + (y - γ) ^ 2 := by positivity
      field_simp [hη.ne', hR.ne']

private lemma gamma_correction (η y : ℝ) (a : ℂ) (ha : a = 0 ∨ a = 1)
    (hη : 0 < η) (hη' : η ≤ 1 / 16) :
    ‖(G ((point (5 / 2) y + a) / 2) - G ((point η y + a) / 2)) / 2‖ ≤ 5 := by
  let zA := (point (5 / 2) y + a) / 2
  let zB := (point η y + a) / 2
  have haR : 0 ≤ a.re := by rcases ha with h | h <;> simp [h]
  have hA : 1 ≤ zA.re := by
    simp only [zA, Complex.div_ofNat_re, Complex.add_re, point_re]
    linarith
  have hB : 1 / 4 ≤ zB.re := by
    simp only [zB, Complex.div_ofNat_re, Complex.add_re, point_re]
    linarith
  have hsA : 1 ≤ (zA + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hsB : 1 ≤ (zB + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hz : zA + 1 - (zB + 1) = (((5 / 2 - η) / 2 : ℝ) : ℂ) := by
    dsimp only [zA, zB, point]
    push_cast
    ring
  have hnorm : ‖zA + 1 - (zB + 1)‖ ≤ 5 / 4 := by
    rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hs := Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.RSBounds.BacklundGammaPhase.norm_digamma_sub_le_of_re_ge
    (N := 1) le_rfl hsA hsB
  have hshift : ‖Complex.digamma (zA + 1) - Complex.digamma (zB + 1)‖ ≤ 5 / 2 := by
    linarith only [hs, hnorm]
  have hne (z : ℂ) (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
    intro he
    rw [he, Complex.neg_re, Complex.natCast_re] at hz
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hinv (z : ℂ) {b : ℝ} (hb : 0 < b) (hz : b ≤ z.re) : ‖z⁻¹‖ ≤ b⁻¹ := by
    have hn := hz.trans (Complex.re_le_norm z)
    rw [norm_inv]
    exact (inv_le_inv₀ (hb.trans_le hn) hb).2 hn
  have hiA : ‖zA⁻¹‖ ≤ 1 := by
    simpa only [inv_one] using hinv zA zero_lt_one hA
  have hiB : ‖zB⁻¹‖ ≤ 4 := by
    simpa only [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] using
      hinv zB (by norm_num : 0 < (1 / 4 : ℝ)) hB
  have he : Complex.digamma zA - Complex.digamma zB =
      (Complex.digamma (zA + 1) - Complex.digamma (zB + 1)) + zB⁻¹ - zA⁻¹ := by
    rw [Complex.digamma_apply_add_one _ (hne zA (by linarith)),
      Complex.digamma_apply_add_one _ (hne zB (by linarith))]
    ring
  change ‖(Complex.digamma zA - Complex.digamma zB) / 2‖ ≤ _
  rw [he, norm_div, Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith only [hshift, hiA, hiB]

private lemma poisson_envelope_common (hGRH : GRH) {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 16) (y : ℝ) (pred : ℝ → Prop) [DecidablePred pred] :
    ‖(G ((point (5 / 2) y + P q χ) / 2) - G ((point η y + P q χ) / 2)) / 2 +
      ∑' γ : ℝ, if pred γ then K q χ η y γ else 0‖ ≤ Aenv q η y := by
  let L := Real.log (2 * (q : ℝ))
  let a := P q χ
  let k := K q χ η y
  let k' (γ : ℝ) := if pred γ then k γ else 0
  let z (γ : ℝ) := (M q χ γ : ℝ) * (5 / 2) / ((5 / 2) ^ 2 + (y - γ) ^ 2)
  have ha : a = 0 ∨ a = 1 := by dsimp [a, P]; split <;> simp
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have hL : (3 / 2 : ℝ) ≤ L := ConcZeroFullViaHadamard.log_lower_three hq
  have hl' : Real.log ((q : ℝ) / Real.pi) ≤ L :=
    Real.log_le_log (by positivity) (by
      have hp := div_le_self hq0.le (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)
      linarith)
  have hh := Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
    hGRH q hq χ hχ η y hη
  have hA := Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
    hGRH q hq χ hχ (5 / 2) y (by norm_num)
  have hk : Summable (fun γ => ‖k γ‖) := hh.1
  have hk' : Summable (fun γ => ‖k' γ‖) :=
    hk.of_nonneg_of_le (fun _ => norm_nonneg _) (fun γ => by dsimp only [k']; split_ifs <;> simp)
  have hz : Summable z := hA.2.2.1
  have he :
      (∑' γ, z γ) = (D q χ (point (5 / 2) y)).re + Real.log ((q : ℝ) / Real.pi) / 2 +
        (G ((point (5 / 2) y + a) / 2)).re / 2 := hA.2.2.2
  have heuler : (D q χ (point (5 / 2) y)).re ≤ 2 :=
    WindowEuler.re_le χ _ (by rw [point_re]; norm_num)
  have hgam : (G ((point (5 / 2) y + a) / 2)).re ≤ Real.log (2 + 5 / 2 + |y|) + 3 :=
    AnchoredWindowGamma.gamma_bound (5 / 2) y a (by norm_num) ha
  have hlogy : Real.log (2 + 5 / 2 + |y|) ≤ 7 / 2 + |y| := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 + 5 / 2 + |y|)
    linarith
  have hz_le : (∑' γ, z γ) ≤ 21 / 4 + L / 2 + |y| / 2 := by
    rw [he]
    linarith only [hl', heuler, hgam, hlogy]
  have hksum : ‖∑' γ, k' γ‖ ≤ ((5 / 2 : ℝ) / η) * (21 / 4 + L / 2 + |y| / 2) := by
    calc
      ‖∑' γ, k' γ‖ ≤ ∑' γ, ‖k' γ‖ := norm_tsum_le_tsum_norm hk'
      _ ≤ ∑' γ, ((5 / 2 : ℝ) / η) * z γ :=
        hk'.tsum_le_tsum (fun γ => by
          dsimp only [k']
          split_ifs
          · exact term_bound hη hη' (M q χ γ)
          · rw [norm_zero]
            dsimp only [z]
            positivity) (hz.mul_left _)
      _ = ((5 / 2 : ℝ) / η) * (∑' γ, z γ) := tsum_mul_left
      _ ≤ ((5 / 2 : ℝ) / η) * (21 / 4 + L / 2 + |y| / 2) :=
        mul_le_mul_of_nonneg_left hz_le (by positivity)
  have hgamma := gamma_correction η y a ha hη hη'
  refine (norm_add_le _ _).trans ((add_le_add hgamma hksum).trans ?_)
  change 5 + ((5 / 2 : ℝ) / η) * (21 / 4 + L / 2 + |y| / 2) ≤ L / η * (16 + |y|)
  rw [show L / η * (16 + |y|) = L * (16 + |y|) / η by ring, le_div_iff₀ hη]
  have hmul : ((5 / 2 : ℝ) / η) * (21 / 4 + L / 2 + |y| / 2) * η =
      (5 / 2) * (21 / 4 + L / 2 + |y| / 2) := by
    rw [mul_right_comm, div_mul_cancel₀ _ hη.ne']
  rw [add_mul, hmul]
  nlinarith only [hL, hη', abs_nonneg y]

private lemma full_envelope (hGRH : GRH) {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 16) (y : ℝ) :
    ‖full q χ η y‖ ≤ Aenv q η y := by
  have hh := Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
    hGRH q hq χ hχ η y hη
  have hfull : full q χ η y =
      (G ((point (5 / 2) y + P q χ) / 2) - G ((point η y + P q χ) / 2)) / 2 +
        ∑' γ : ℝ, if True then K q χ η y γ else 0 := by
    have h1 : full q χ η y =
        (∑' γ : ℝ, K q χ η y γ) +
          (G ((point (5 / 2) y + P q χ) / 2) - G ((point η y + P q χ) / 2)) / 2 := hh.2.1
    rw [h1, add_comm]
    simp
  rw [hfull]
  exact poisson_envelope_common hGRH hq χ hχ hη hη' y (fun _ => True)

private lemma trunc_envelope (hGRH : GRH) {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (R : ℝ) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 16) (y : ℝ) :
    ‖T q χ R η y‖ ≤ Aenv q η y := by
  dsimp only [T]
  exact poisson_envelope_common hGRH hq χ hχ hη hη' y
    (fun γ => χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R)

private lemma pointwise_ext_dom {q : ℕ} [NeZero q] (hq : 3 ≤ q) {η : ℝ} (hη : 0 < η)
    (g : DirichletCharacter ℂ q → ℝ → ℂ)
    (hg : ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ y : ℝ, ‖g χ y‖ ≤ Aenv q η y)
    (p : ℝ × ℝ) :
    ‖W (point η p.1) (point η p.2) *
      (∑ χ ∈ prim q, χ (-1 : ZMod q) * g χ p.1 * g (star χ) p.2)‖ ≤ extDom q η p := by
  have hL : (3 / 2 : ℝ) ≤ Real.log (2 * (q : ℝ)) := ConcZeroFullViaHadamard.log_lower_three hq
  have hA (x : ℝ) : 0 ≤ Aenv q η x := by
    unfold Aenv
    have h1 : 0 ≤ Real.log (2 * (q : ℝ)) / η := by positivity
    have h2 : 0 ≤ 16 + |x| := by positivity
    exact mul_nonneg h1 h2
  have hcount : (prim q).card ≤ q := by
    have h := Finset.card_le_univ (prim q)
    rw [← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at h
    exact h.trans q.totient_le
  have hsum : ‖∑ χ ∈ prim q, χ (-1 : ZMod q) * g χ p.1 * g (star χ) p.2‖ ≤
      (q : ℝ) * (Aenv q η p.1 * Aenv q η p.2) := by
    calc
      ‖∑ χ ∈ prim q, χ (-1 : ZMod q) * g χ p.1 * g (star χ) p.2‖
          ≤ ∑ χ ∈ prim q, ‖χ (-1 : ZMod q) * g χ p.1 * g (star χ) p.2‖ := norm_sum_le _ _
      _ ≤ ∑ _χ ∈ prim q, (Aenv q η p.1 * Aenv q η p.2) := by
        refine Finset.sum_le_sum fun χ hχ => ?_
        have hp : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
        have hp' : (star χ).IsPrimitive := by rw [MulChar.star_eq_inv]; exact hp.inv
        rw [norm_mul, norm_mul]
        exact mul_le_mul
          ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one (-1 : ZMod q))).trans
            (hg χ hp p.1))
          (hg (star χ) hp' p.2) (norm_nonneg _) (hA p.1)
      _ = ((prim q).card : ℝ) * (Aenv q η p.1 * Aenv q η p.2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (Aenv q η p.1 * Aenv q η p.2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (mul_nonneg (hA p.1) (hA p.2))
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left hsum (norm_nonneg _)).trans_eq (by unfold extDom; ring)

private lemma two_ext_le {η : ℝ} (hη_lo : (2 : ℝ) ^ (-24 : ℝ) ≤ η) :
    2 * ((2 : ℝ) ^ (-90 : ℝ) / η ^ 2) ≤ 1 / 32768 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-24 : ℝ) := by positivity
  have hsq : ((2 : ℝ) ^ (-24 : ℝ)) ^ 2 ≤ η ^ 2 :=
    pow_le_pow_left₀ h2pos.le hη_lo 2
  have hsq_eq : ((2 : ℝ) ^ (-24 : ℝ)) ^ 2 = (2 : ℝ) ^ (-48 : ℝ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-24 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hdiv : (2 : ℝ) ^ (-90 : ℝ) / η ^ 2 ≤ (2 : ℝ) ^ (-90 : ℝ) / (2 : ℝ) ^ (-48 : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by rw [← hsq_eq]; positivity) (hsq_eq ▸ hsq)
  have hpow : (2 : ℝ) ^ (-90 : ℝ) / (2 : ℝ) ^ (-48 : ℝ) = (2 : ℝ) ^ (-42 : ℝ) := by
    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hnum : 2 * (2 : ℝ) ^ (-42 : ℝ) ≤ 1 / 32768 := by
    rw [show (-42 : ℝ) = -((42 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  calc
    2 * ((2 : ℝ) ^ (-90 : ℝ) / η ^ 2)
        ≤ 2 * ((2 : ℝ) ^ (-90 : ℝ) / (2 : ℝ) ^ (-48 : ℝ)) :=
      mul_le_mul_of_nonneg_left hdiv (by norm_num)
    _ = 2 * (2 : ℝ) ^ (-42 : ℝ) := by rw [hpow]
    _ ≤ 1 / 32768 := hnum

private lemma log_div_sqrt_le {N : ℕ} (hN : 4000000000000000000 ≤ N) :
    (N : ℝ) ^ (-1 / 2 : ℝ) * Real.log (N : ℝ) ≤ 1 / 2500 := by
  have hNR : (4000000000000000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos (1 / 4 : ℝ))
    rw [Real.log_rpow hNpos] at h1
    linarith
  have hq : (10000 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      (10000 : ℝ) = ((10000 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10000)]
        norm_num
      _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)
  have hinv : (N : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 / 10000 := by
    rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.rpow_neg hNpos.le,
      show (1 / 10000 : ℝ) = (10000 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) hq
  calc
    (N : ℝ) ^ (-1 / 2 : ℝ) * Real.log (N : ℝ)
        ≤ (N : ℝ) ^ (-1 / 2 : ℝ) * (4 * (N : ℝ) ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 4 * ((N : ℝ) ^ (-1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ = 4 * (N : ℝ) ^ (-1 / 4 : ℝ) := by
      rw [← Real.rpow_add hNpos]
      norm_num
    _ ≤ 4 * (1 / 10000) := mul_le_mul_of_nonneg_left hinv (by norm_num)
    _ = 1 / 2500 := by norm_num

private lemma extract_primes_from_mass {N : ℕ} (hN : 4000000000000000000 ≤ N)
    (hmass : 1 / 8 < mass N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N ∧
      (N : ℝ) ^ (3 / 5 : ℝ) < (p : ℝ) ∧ (N : ℝ) ^ (3 / 5 : ℝ) < (q : ℝ) := by
  let θ : ℕ → ℝ := fun n => if n.Prime then Real.log (n : ℝ) else 0
  let W0 : ℕ → ℝ := fun m => ((m : ℝ) * ((N - m : ℕ) : ℝ)) ^ (1 / 2 : ℝ) / (N : ℝ) ^ 2
  have hW0_eq : ∀ m : ℕ,
      W0 m * ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N - m) =
        ((Real.sqrt (m : ℝ) * ArithmeticFunction.vonMangoldt m) *
          (Real.sqrt ((N - m : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt (N - m))) / (N : ℝ) ^ 2 := by
    intro m
    dsimp only [W0]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (Nat.cast_nonneg m)]
    ring
  have hA_eq :
      (∑ m ∈ Finset.range (N + 1),
        W0 m * ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N - m)) =
      mass N := by
    unfold mass
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun m _ => hW0_eq m
  have hpp := Conjectures.Goldbach.AlpogeRouteRieszWeightedPrimePowerTail N hN 0 le_rfl (by norm_num)
  have hpp_le : mass N - (∑ m ∈ Finset.range (N + 1), W0 m * θ m * θ (N - m)) ≤
      (5 / 3 : ℝ) * (N : ℝ) ^ (-1 / 2 : ℝ) * Real.log (N : ℝ) := by
    rw [← hA_eq]
    simpa only [W0, θ, mul_zero, sub_zero] using hpp.2
  let S_end := (Finset.range (N + 1)).filter (fun m : ℕ =>
    (m : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) ∨ ((N - m : ℕ) : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ))
  let S_mid := (Finset.range (N + 1)).filter (fun m : ℕ =>
    ¬ ((m : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) ∨ ((N - m : ℕ) : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ)))
  have hend := Conjectures.Goldbach.AlpogeRouteRieszEndpointWindowUpper N (by omega) 0 le_rfl (by norm_num)
  have hend_le :
      (∑ m ∈ S_end, W0 m * ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N - m)) ≤
      11 * (N : ℝ) ^ (-3 / 5 : ℝ) * Real.log (N : ℝ) := by
    simpa only [W0, S_end, mul_zero, sub_zero] using hend.2
  have hθ_nonneg : ∀ n : ℕ, 0 ≤ θ n := by
    intro n
    dsimp only [θ]
    split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    · exact le_rfl
  have hθ_le : ∀ n : ℕ, θ n ≤ ArithmeticFunction.vonMangoldt n := by
    intro n
    dsimp only [θ]
    split_ifs with hp
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    · exact ArithmeticFunction.vonMangoldt_nonneg
  have hend_prime :
      (∑ m ∈ S_end, W0 m * θ m * θ (N - m)) ≤
      11 * (N : ℝ) ^ (-3 / 5 : ℝ) * Real.log (N : ℝ) := by
    refine (Finset.sum_le_sum fun m _ => ?_).trans hend_le
    have hWnn : 0 ≤ W0 m := by dsimp only [W0]; positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hθ_le m) hWnn) (hθ_le (N - m))
      (hθ_nonneg _) (mul_nonneg hWnn ArithmeticFunction.vonMangoldt_nonneg)
  have hsplit :
      (∑ m ∈ Finset.range (N + 1), W0 m * θ m * θ (N - m)) =
      (∑ m ∈ S_end, W0 m * θ m * θ (N - m)) + (∑ m ∈ S_mid, W0 m * θ m * θ (N - m)) := by
    symm
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hrpow_cmp : (N : ℝ) ^ (-3 / 5 : ℝ) ≤ (N : ℝ) ^ (-1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hbase := log_div_sqrt_le hN
  have herr1 : (5 / 3 : ℝ) * (N : ℝ) ^ (-1 / 2 : ℝ) * Real.log (N : ℝ) ≤ 1 / 1500 := by
    nlinarith
  have herr2 : 11 * (N : ℝ) ^ (-3 / 5 : ℝ) * Real.log (N : ℝ) ≤ 11 / 2500 := by
    have h1 : (N : ℝ) ^ (-3 / 5 : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) ^ (-1 / 2 : ℝ) * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_right hrpow_cmp hlog_nn
    nlinarith
  have hmid_pos : 0 < ∑ m ∈ S_mid, W0 m * θ m * θ (N - m) := by
    linarith
  have hne : ∃ m ∈ S_mid, W0 m * θ m * θ (N - m) ≠ 0 := by
    by_contra! hall
    have hzero : (∑ m ∈ S_mid, W0 m * θ m * θ (N - m)) = 0 := Finset.sum_eq_zero hall
    linarith
  obtain ⟨m, hm_mem, hm_nz⟩ := hne
  obtain ⟨hm_rng, hm_not⟩ := Finset.mem_filter.mp hm_mem
  push Not at hm_not
  have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_rng)
  have hθm_nz : θ m ≠ 0 := by
    intro h0
    apply hm_nz
    simp [h0]
  have hθNm_nz : θ (N - m) ≠ 0 := by
    intro h0
    apply hm_nz
    simp [h0]
  have hm_prime : m.Prime := by
    by_contra hnp
    exact hθm_nz (by simp [θ, hnp])
  have hNm_prime : (N - m).Prime := by
    by_contra hnp
    exact hθNm_nz (by simp [θ, hnp])
  exact ⟨m, N - m, hm_prime, hNm_prime, by omega, hm_not.1, hm_not.2⟩

private lemma re_integral_sub_le {s : Set (ℝ × ℝ)} {g1 g2 : ℝ × ℝ → ℂ}
    (h1 : Integrable g1) (h2 : Integrable g2) :
    (∫ p : ℝ × ℝ in s, (g1 p - g2 p)).re ≤
      (∫ p : ℝ × ℝ in s, ‖g1 p‖) + (∫ p : ℝ × ℝ in s, ‖g2 p‖) := by
  have hsub : IntegrableOn (fun p => ‖g1 p - g2 p‖) s :=
    (h1.sub h2).norm.integrableOn
  have hsum : IntegrableOn (fun p => ‖g1 p‖ + ‖g2 p‖) s :=
    (h1.norm.add h2.norm).integrableOn
  calc
    (∫ p : ℝ × ℝ in s, (g1 p - g2 p)).re
        ≤ ‖∫ p : ℝ × ℝ in s, (g1 p - g2 p)‖ := Complex.re_le_norm _
    _ ≤ ∫ p : ℝ × ℝ in s, ‖g1 p - g2 p‖ :=
      MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ p : ℝ × ℝ in s, (‖g1 p‖ + ‖g2 p‖) :=
      integral_mono hsub hsum fun p => norm_sub_le _ _
    _ = (∫ p : ℝ × ℝ in s, ‖g1 p‖) + (∫ p : ℝ × ℝ in s, ‖g2 p‖) :=
      integral_add h1.norm.integrableOn h2.norm.integrableOn

set_option maxHeartbeats 1200000 in
private lemma spectrum_diff_bound (hGRH : GRH) {η : ℝ}
    (hη_lo : (2 : ℝ) ^ (-24 : ℝ) ≤ η) (hη1 : η ≤ 1 / 16)
    {N : ℕ} (hN : 4000000000000000000 ≤ N) :
    let Q := N.divisors.filter (fun q => 3 ≤ q)
    let scale := (N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2)
    let E_spec := scale * (∑ q ∈ Q,
      if hq : q = 0 then 0 else
        (∫ p : ℝ × ℝ,
          W (point η p.1) (point η p.2) * phase N p *
            (∑ χ ∈ @prim q ⟨hq⟩, χ (-1 : ZMod q) *
              @T q ⟨hq⟩ χ (Rfun q η) η p.1 * @T q ⟨hq⟩ (star χ) (Rfun q η) η p.2)).re)
    let L_spec :=
      (∑ q ∈ Q,
        if hq : q = 0 then 0 else
          ∫ p : ℝ × ℝ,
            (N : ℂ) ^ (point η p.1 + point η p.2) *
              W (point η p.1) (point η p.2) *
              @pairs0 q ⟨hq⟩ (point η p.1) (point η p.2)).re /
        ((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2)
    E_spec - L_spec ≤ 1 / 2048 + 1 / 8192 + 1 / 32768 := by
  intro Q scale E_spec L_spec
  have hη : 0 < η := lt_of_lt_of_le (by positivity) hη_lo
  have hN0 : 0 < N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  have hφ : (0 : ℝ) < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hN0
  have hscale_pos : 0 < scale := by dsimp only [scale]; positivity
  let α : ℝ := 5 / 2 - η
  have hα0 : 0 ≤ α := by dsimp only [α]; linarith
  have hα1 : α ≤ 5 / 2 := by dsimp only [α]; linarith
  let cN : ℝ := (N : ℝ) * (N : ℝ) ^ (2 * η)
  have hcN_pos : 0 < cN := by dsimp only [cN]; positivity
  have hcN_ne : (cN : ℂ) ≠ 0 := by exact_mod_cast hcN_pos.ne'
  let fActual (q : ℕ) [NeZero q] (p : ℝ × ℝ) : ℂ :=
    W (point η p.1) (point η p.2) * phase N p * pairs0 q (point η p.1) (point η p.2)
  let fAnchor (q : ℕ) [NeZero q] (p : ℝ × ℝ) : ℂ :=
    W (point η p.1) (point η p.2) * phase N p *
      (pairs q α 0 (point η p.1) (point η p.2) +
        pairs q 0 α (point η p.1) (point η p.2) -
        pairs q α α (point η p.1) (point η p.2))
  let fFull (q : ℕ) [NeZero q] (p : ℝ × ℝ) : ℂ :=
    W (point η p.1) (point η p.2) * phase N p *
      (∑ χ ∈ prim q, χ (-1 : ZMod q) * full q χ η p.1 * full q (star χ) η p.2)
  let fTrunc (q : ℕ) [NeZero q] (p : ℝ × ℝ) : ℂ :=
    W (point η p.1) (point η p.2) * phase N p *
      (∑ χ ∈ prim q, χ (-1 : ZMod q) * T q χ (Rfun q η) η p.1 * T q (star χ) (Rfun q η) η p.2)
  have hShifted (q : ℕ) [NeZero q] (hq : 3 ≤ q) (a b : ℝ)
      (ha0 : 0 ≤ a) (ha1 : a ≤ 5 / 2) (hb0 : 0 ≤ b) (hb1 : b ≤ 5 / 2) :
      MeasureTheory.Integrable (fun p : ℝ × ℝ =>
        W (point η p.1) (point η p.2) * phase N p * pairs q a b (point η p.1) (point η p.2)) := by
    have hS := (ConcAnchorBudget.per hGRH hN2 hq hη hη1 ha0 ha1 hb0 hb1).1
    have hmul := hS.const_mul ((cN : ℂ)⁻¹)
    refine hmul.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    have hcp : (N : ℂ) ^ (point η p.1 + point η p.2) = (cN : ℂ) * phase N p :=
      cpow_line_add hN0 η p
    change (cN : ℂ)⁻¹ *
      ((N : ℂ) ^ (point η p.1 + point η p.2) * W (point η p.1) (point η p.2) *
        pairs q a b (point η p.1) (point η p.2)) = _
    rw [hcp]
    field_simp [hcN_ne]
  have hIntActual (q : ℕ) [NeZero q] (hq : 3 ≤ q) : Integrable (fActual q) := by
    have h0 := hShifted q hq 0 0 le_rfl (by norm_num) le_rfl (by norm_num)
    refine h0.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [fActual]
    rw [pairs_zero_zero]
  have hIntAnchor (q : ℕ) [NeZero q] (hq : 3 ≤ q) : Integrable (fAnchor q) := by
    have h1 := hShifted q hq α 0 hα0 hα1 le_rfl (by norm_num)
    have h2 := hShifted q hq 0 α le_rfl (by norm_num) hα0 hα1
    have h3 := hShifted q hq α α hα0 hα1 hα0 hα1
    refine ((h1.add h2).sub h3).congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [fAnchor, Pi.add_apply, Pi.sub_apply]
    ring
  have hFull_eq (q : ℕ) [NeZero q] : fFull q = fActual q - fAnchor q := by
    funext p
    dsimp only [fFull, fActual, fAnchor, Pi.sub_apply]
    rw [full_eq_actual_sub_anchor q η p]
    ring
  have hIntFull (q : ℕ) [NeZero q] (hq : 3 ≤ q) : Integrable (fFull q) := by
    rw [hFull_eq q]
    exact (hIntActual q hq).sub (hIntAnchor q hq)
  have hIntTrunc (q : ℕ) [NeZero q] (hq : 3 ≤ q) : Integrable (fTrunc q) := by
    exact (Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedParityEnergyIdentity
      hGRH q N hq hN2 (Rfun q η) η (Rfun_nonneg q hη) hη hη1).1
  have hL_eq :
      L_spec = scale * (∑ q ∈ Q, if hq : q = 0 then 0 else (∫ p : ℝ × ℝ, @fActual q ⟨hq⟩ p).re) := by
    dsimp only [L_spec, scale]
    have hsum_eq :
        (∑ q ∈ Q, if hq : q = 0 then 0 else
          ∫ p : ℝ × ℝ,
            (N : ℂ) ^ (point η p.1 + point η p.2) *
              W (point η p.1) (point η p.2) *
              @pairs0 q ⟨hq⟩ (point η p.1) (point η p.2)) =
        (cN : ℂ) * (∑ q ∈ Q, if hq : q = 0 then 0 else ∫ p : ℝ × ℝ, @fActual q ⟨hq⟩ p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : q = 0
      · simp [hq]
      · simp only [dite_eq_right hq]
        have : NeZero q := ⟨hq⟩
        rw [← MeasureTheory.integral_const_mul]
        congr 1
        funext p
        dsimp only [fActual]
        rw [cpow_line_add hN0 η p]
        ring
    rw [hsum_eq, Complex.re_ofReal_mul, Complex.re_sum]
    have hre_ite :
        (∑ q ∈ Q, (if hq : q = 0 then (0 : ℂ) else ∫ p : ℝ × ℝ, @fActual q ⟨hq⟩ p).re) =
        ∑ q ∈ Q, if hq : q = 0 then 0 else (∫ p : ℝ × ℝ, @fActual q ⟨hq⟩ p).re := by
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp
    rw [hre_ite]
    dsimp only [cN]
    field_simp [hNR.ne', hφ.ne']
  let anchorSum : ℂ :=
    (∑ q ∈ Q, if hq : q = 0 then 0 else
      ∫ p : ℝ × ℝ,
        (N : ℂ) ^ (point η p.1 + point η p.2) * W (point η p.1) (point η p.2) *
          (@pairs q ⟨hq⟩ α 0 (point η p.1) (point η p.2) +
            @pairs q ⟨hq⟩ 0 α (point η p.1) (point η p.2) -
            @pairs q ⟨hq⟩ α α (point η p.1) (point η p.2))) /
      (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)
  have hAnchorNorm : ‖anchorSum‖ ≤ 1 / 2048 :=
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchorFullBudget hGRH η hη hη1 N hN
  have hAnchorRe :
      anchorSum.re =
        scale * (∑ q ∈ Q, if hq : q = 0 then 0 else (∫ p : ℝ × ℝ, @fAnchor q ⟨hq⟩ p).re) := by
    dsimp only [anchorSum, scale]
    have hsum_eq :
        (∑ q ∈ Q, if hq : q = 0 then 0 else
          ∫ p : ℝ × ℝ,
            (N : ℂ) ^ (point η p.1 + point η p.2) * W (point η p.1) (point η p.2) *
              (@pairs q ⟨hq⟩ α 0 (point η p.1) (point η p.2) +
                @pairs q ⟨hq⟩ 0 α (point η p.1) (point η p.2) -
                @pairs q ⟨hq⟩ α α (point η p.1) (point η p.2))) =
        (cN : ℂ) * (∑ q ∈ Q, if hq : q = 0 then 0 else ∫ p : ℝ × ℝ, @fAnchor q ⟨hq⟩ p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : q = 0
      · simp [hq]
      · simp only [dite_eq_right hq]
        have : NeZero q := ⟨hq⟩
        rw [← MeasureTheory.integral_const_mul]
        congr 1
        funext p
        dsimp only [fAnchor]
        rw [cpow_line_add hN0 η p]
        ring
    rw [hsum_eq, Complex.div_ofReal_re, Complex.re_ofReal_mul, Complex.re_sum]
    have hre_ite :
        (∑ q ∈ Q, (if hq : q = 0 then (0 : ℂ) else ∫ p : ℝ × ℝ, @fAnchor q ⟨hq⟩ p).re) =
        ∑ q ∈ Q, if hq : q = 0 then 0 else (∫ p : ℝ × ℝ, @fAnchor q ⟨hq⟩ p).re := by
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp
    rw [hre_ite]
    dsimp only [cN]
    field_simp [hNR.ne', hφ.ne']
  have hAnchorBound : -anchorSum.re ≤ 1 / 2048 := by
    have h1 : |anchorSum.re| ≤ ‖anchorSum‖ := Complex.abs_re_le_norm anchorSum
    linarith [(abs_le.mp (h1.trans hAnchorNorm)).1]
  have hExtKern := Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedKernelExterior η hη hη1
  let boxTerm (q : ℕ) : ℝ :=
    if hq : q = 0 then 0 else
      ∫ p : ℝ × ℝ in boxSet q,
        ‖W (point η p.1) (point η p.2) *
          (∑ χ ∈ @prim q ⟨hq⟩, χ (-1 : ZMod q) *
            (@full q ⟨hq⟩ χ η p.1 * @full q ⟨hq⟩ (star χ) η p.2 -
              @T q ⟨hq⟩ χ (Rfun q η) η p.1 * @T q ⟨hq⟩ (star χ) (Rfun q η) η p.2))‖
  let extTerm (q : ℕ) : ℝ :=
    ∫ p : ℝ × ℝ in outSet q, extDom q η p
  have hper_q : ∀ q ∈ Q,
      (if hq : q = 0 then 0 else (∫ p : ℝ × ℝ, @fTrunc q ⟨hq⟩ p).re) -
        (if hq : q = 0 then 0 else (∫ p : ℝ × ℝ, @fActual q ⟨hq⟩ p).re) ≤
        -(if hq : q = 0 then 0 else (∫ p : ℝ × ℝ, @fAnchor q ⟨hq⟩ p).re) +
          boxTerm q + extTerm q + extTerm q := by
    intro q hq
    have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2
    have hq0 : q ≠ 0 := by omega
    have : NeZero q := ⟨hq0⟩
    simp only [dite_eq_right hq0, boxTerm, extTerm]
    have hiA := hIntActual q hq3
    have hiAn := hIntAnchor q hq3
    have hiF := hIntFull q hq3
    have hiT := hIntTrunc q hq3
    have hsplit_int :
        (∫ p : ℝ × ℝ, fTrunc q p) - (∫ p : ℝ × ℝ, fActual q p) =
          -(∫ p : ℝ × ℝ, fAnchor q p) +
            (∫ p : ℝ × ℝ in boxSet q, (fTrunc q p - fFull q p)) +
            (∫ p : ℝ × ℝ in outSet q, (fTrunc q p - fFull q p)) := by
      have hF_int : (∫ p : ℝ × ℝ, fFull q p) = (∫ p : ℝ × ℝ, fActual q p) - (∫ p : ℝ × ℝ, fAnchor q p) := by
        rw [hFull_eq q]
        exact integral_sub hiA hiAn
      have hcomp := integral_add_compl (boxSet_measurable q) (hiT.sub hiF)
      rw [boxSet_compl q] at hcomp
      have hdiff_eq : (∫ p : ℝ × ℝ, (fTrunc q - fFull q) p) =
          (∫ p : ℝ × ℝ, fTrunc q p) - (∫ p : ℝ × ℝ, fFull q p) := integral_sub hiT hiF
      rw [hdiff_eq, hF_int] at hcomp
      linear_combination -hcomp
    have hre_split :
        (∫ p : ℝ × ℝ, fTrunc q p).re - (∫ p : ℝ × ℝ, fActual q p).re =
          -(∫ p : ℝ × ℝ, fAnchor q p).re +
            (∫ p : ℝ × ℝ in boxSet q, (fTrunc q p - fFull q p)).re +
            (∫ p : ℝ × ℝ in outSet q, (fTrunc q p - fFull q p)).re := by
      have h := congrArg Complex.re hsplit_int
      simpa only [Complex.sub_re, Complex.add_re, Complex.neg_re] using h
    rw [hre_split]
    have hbox_le :
        (∫ p : ℝ × ℝ in boxSet q, (fTrunc q p - fFull q p)).re ≤
          ∫ p : ℝ × ℝ in boxSet q,
            ‖W (point η p.1) (point η p.2) *
              (∑ χ ∈ prim q, χ (-1 : ZMod q) *
                (full q χ η p.1 * full q (star χ) η p.2 -
                  T q χ (Rfun q η) η p.1 * T q (star χ) (Rfun q η) η p.2))‖ := by
      calc
        (∫ p : ℝ × ℝ in boxSet q, (fTrunc q p - fFull q p)).re
            ≤ ‖∫ p : ℝ × ℝ in boxSet q, (fTrunc q p - fFull q p)‖ := Complex.re_le_norm _
        _ ≤ ∫ p : ℝ × ℝ in boxSet q, ‖fTrunc q p - fFull q p‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
        _ = _ := by
          congr 1
          funext p
          rw [norm_sub_rev]
          have hfac : fFull q p - fTrunc q p =
              phase N p * (W (point η p.1) (point η p.2) *
                (∑ χ ∈ prim q, χ (-1 : ZMod q) *
                  (full q χ η p.1 * full q (star χ) η p.2 -
                    T q χ (Rfun q η) η p.1 * T q (star χ) (Rfun q η) η p.2))) := by
            dsimp only [fFull, fTrunc]
            have hsum :
                (∑ χ ∈ prim q, χ (-1 : ZMod q) * full q χ η p.1 * full q (star χ) η p.2) -
                (∑ χ ∈ prim q, χ (-1 : ZMod q) * T q χ (Rfun q η) η p.1 * T q (star χ) (Rfun q η) η p.2) =
                ∑ χ ∈ prim q, χ (-1 : ZMod q) *
                  (full q χ η p.1 * full q (star χ) η p.2 -
                    T q χ (Rfun q η) η p.1 * T q (star χ) (Rfun q η) η p.2) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun χ _ => by ring
            calc
              W (point η p.1) (point η p.2) * phase N p *
                  (∑ χ ∈ prim q, χ (-1 : ZMod q) * full q χ η p.1 * full q (star χ) η p.2) -
                W (point η p.1) (point η p.2) * phase N p *
                  (∑ χ ∈ prim q, χ (-1 : ZMod q) * T q χ (Rfun q η) η p.1 * T q (star χ) (Rfun q η) η p.2)
                  = phase N p * (W (point η p.1) (point η p.2) *
                    ((∑ χ ∈ prim q, χ (-1 : ZMod q) * full q χ η p.1 * full q (star χ) η p.2) -
                     (∑ χ ∈ prim q, χ (-1 : ZMod q) * T q χ (Rfun q η) η p.1 * T q (star χ) (Rfun q η) η p.2))) := by
                  ring
              _ = _ := by rw [hsum]
          rw [hfac, norm_mul, norm_phase, one_mul]
    have hdom_int : Integrable (extDom q η) := hExtKern.1 q hq3
    have hout_T : (∫ p : ℝ × ℝ in outSet q, ‖fTrunc q p‖) ≤ ∫ p : ℝ × ℝ in outSet q, extDom q η p := by
      refine integral_mono hiT.norm.integrableOn hdom_int.integrableOn fun p => ?_
      dsimp only [fTrunc]
      rw [show W (point η p.1) (point η p.2) * phase N p *
          (∑ χ ∈ prim q, χ (-1 : ZMod q) * T q χ (Rfun q η) η p.1 * T q (star χ) (Rfun q η) η p.2) =
          phase N p * (W (point η p.1) (point η p.2) *
          (∑ χ ∈ prim q, χ (-1 : ZMod q) * T q χ (Rfun q η) η p.1 * T q (star χ) (Rfun q η) η p.2)) by ring]
      rw [norm_mul, norm_phase, one_mul]
      exact pointwise_ext_dom hq3 hη (fun χ y => T q χ (Rfun q η) η y)
        (fun χ hχ y => trunc_envelope hGRH hq3 χ hχ (Rfun q η) hη hη1 y) p
    have hout_F : (∫ p : ℝ × ℝ in outSet q, ‖fFull q p‖) ≤ ∫ p : ℝ × ℝ in outSet q, extDom q η p := by
      refine integral_mono hiF.norm.integrableOn hdom_int.integrableOn fun p => ?_
      dsimp only [fFull]
      rw [show W (point η p.1) (point η p.2) * phase N p *
          (∑ χ ∈ prim q, χ (-1 : ZMod q) * full q χ η p.1 * full q (star χ) η p.2) =
          phase N p * (W (point η p.1) (point η p.2) *
          (∑ χ ∈ prim q, χ (-1 : ZMod q) * full q χ η p.1 * full q (star χ) η p.2)) by ring]
      rw [norm_mul, norm_phase, one_mul]
      exact pointwise_ext_dom hq3 hη (fun χ y => full q χ η y)
        (fun χ hχ y => full_envelope hGRH hq3 χ hχ hη hη1 y) p
    have hout_le :
        (∫ p : ℝ × ℝ in outSet q, (fTrunc q p - fFull q p)).re ≤
          (∫ p : ℝ × ℝ in outSet q, extDom q η p) + (∫ p : ℝ × ℝ in outSet q, extDom q η p) :=
      (re_integral_sub_le (s := outSet q) hiT hiF).trans (add_le_add hout_T hout_F)
    linarith
  have hsum_per_q := Finset.sum_le_sum hper_q
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum_per_q
  have hdiff_le :
      E_spec - L_spec ≤
        -anchorSum.re + scale * (∑ q ∈ Q, boxTerm q) +
          2 * (scale * (∑ q ∈ Q, extTerm q)) := by
    have hE_eq : E_spec =
        scale * (∑ q ∈ Q, if hq : q = 0 then 0 else (∫ p : ℝ × ℝ, @fTrunc q ⟨hq⟩ p).re) := rfl
    rw [hE_eq, hL_eq, hAnchorRe]
    have hmul := mul_le_mul_of_nonneg_left hsum_per_q hscale_pos.le
    linarith
  have hBoxBound : scale * (∑ q ∈ Q, boxTerm q) ≤ 1 / 8192 :=
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedZeroWindowBudget hGRH η hη hη1 N hN
  have hExtBound : scale * (∑ q ∈ Q, extTerm q) ≤ (2 : ℝ) ^ (-90 : ℝ) / η ^ 2 :=
    hExtKern.2 N hN
  have hExtTotal : 2 * (scale * (∑ q ∈ Q, extTerm q)) ≤ 1 / 32768 :=
    (mul_le_mul_of_nonneg_left hExtBound (by norm_num)).trans (two_ext_le hη_lo)
  linarith

end
end ConcentratedEnergyToPrimes

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedEnergyToPrimes : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let point := fun (u y : ℝ) => ((1/2+u : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let G := fun z : ℂ => deriv Complex.Gamma z / Complex.Gamma z
    let P := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
      if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1
    let M := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) =>
      (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
    let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) =>
      deriv χ.LFunction z / χ.LFunction z
    let K := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u y γ : ℝ) =>
      (M q χ γ : ℂ)*((point u y-point 0 γ)⁻¹-(point (5/2) y-point 0 γ)⁻¹)
    let m := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R γ : ℝ) =>
      if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R then M q χ γ else 0
    let Z := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R u : ℝ) =>
      ∑' γ : ℝ, (m q χ R γ : ℂ)*Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
    let B := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η u : ℝ) =>
      let a : ℝ := (P q χ).re
      let e := Real.exp (-η*u)-Real.exp (-(5/2)*u)
      let b := (Real.exp (-(1/2+a+η)*u)-Real.exp (-(3+a)*u))/(1-Real.exp (-2*u))
      (e : ℂ)*Z q χ R u+(b : ℂ)
    let T := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η y : ℝ) =>
      let a := P q χ
      let s := point η y
      let S := point (5/2) y
      (G ((S+a)/2)-G ((s+a)/2))/2 +
        ∑' γ : ℝ, if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R
          then K q χ η y γ else 0
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((x^64*Real.exp (84*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let J := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (j : ℕ) (R η θ : ℝ) =>
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        let x := Real.exp u/(N : ℝ)
        B q χ R η u *
          ((x^(1+η+(j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(x : ℂ))
    let prim := fun (q : ℕ) [NeZero q] =>
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let realForm := fun (q N : ℕ) [NeZero q] (R η θ : ℝ) =>
      (1-|θ|) * ∑ χ ∈ prim q, (χ (-1 : ZMod q)).re *
        ∑ j ∈ Finset.range 65,
          let x := Complex.exp (-((Real.pi*θ : ℝ) : ℂ)*Complex.I)*J q N χ j R η θ
          let y := Complex.exp (((Real.pi*θ : ℝ) : ℂ)*Complex.I)*J q N χ (64-j) R η (-θ)
          (Nat.choose 64 j : ℝ)*(‖x+y‖^2-‖x-y‖^2)
    let Pmain := fun N : ℕ =>
      (Real.pi/8)*(N : ℝ)/(N.totient : ℝ)*
        (∫ u : ℝ in Set.Ioi (0 : ℝ), u^2*(w u).re)
    let R := fun (q : ℕ) (η : ℝ) =>
      80*Real.log (2*(q : ℝ))+440+(2 : ℝ)^40*Real.sqrt (2*(q : ℝ))/η^2
    let E := fun (N : ℕ) (η : ℝ) =>
      (N : ℝ)^(2*η)/(N.totient : ℝ)*(Real.exp 84/4)*
        (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
          if hq : q = 0 then 0 else
            ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, @realForm q N ⟨hq⟩ (R q η) η θ)
    GRH → ∀ η : ℝ, (2 : ℝ)^(-24 : ℝ) ≤ η → η ≤ 1/16 →
      ∀ N : ℕ, 4000000000000000000 ≤ N → Even N →
        1/6 ≤ Pmain N+E N η →
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N ∧
          (N : ℝ)^(3/5 : ℝ) < (p : ℝ) ∧ (N : ℝ)^(3/5 : ℝ) < (q : ℝ)) := by
  classical
  intro _GRH _point _G _P _M _D _K _m _Z _B _T _sinc _w _W _J _prim _realForm _Pmain _R _E
    hGRH η hη_lo hη1 N hN hEven hLower
  have hη : 0 < η := lt_of_lt_of_le (by positivity) hη_lo
  have hN2 : 2 ≤ N := by omega
  let Q := N.divisors.filter (fun q => 3 ≤ q)
  have hE_eq :
      _E N η =
      (N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) *
        (∑ q ∈ Q, if hq : q = 0 then 0 else
          (∫ p : ℝ × ℝ,
            ConcentratedEnergyToPrimes.W (ConcentratedEnergyToPrimes.point η p.1)
              (ConcentratedEnergyToPrimes.point η p.2) *
              ConcentratedEnergyToPrimes.phase N p *
              (∑ χ ∈ @ConcentratedEnergyToPrimes.prim q ⟨hq⟩, χ (-1 : ZMod q) *
                @ConcentratedEnergyToPrimes.T q ⟨hq⟩ χ (ConcentratedEnergyToPrimes.Rfun q η) η p.1 *
                @ConcentratedEnergyToPrimes.T q ⟨hq⟩ (star χ) (ConcentratedEnergyToPrimes.Rfun q η) η p.2)).re) := by
    dsimp only [_E]
    change (N : ℝ) ^ (2 * η) / (N.totient : ℝ) * (Real.exp 84 / 4) *
        (∑ q ∈ Q, if hq : q = 0 then 0 else
          ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, @_realForm q N ⟨hq⟩ (_R q η) η θ) = _
    have hsum_eq :
        (Real.exp 84 / 4) *
          (∑ q ∈ Q, if hq : q = 0 then 0 else
            ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, @_realForm q N ⟨hq⟩ (_R q η) η θ) =
        (∑ q ∈ Q, if hq : q = 0 then 0 else
          (∫ p : ℝ × ℝ,
            ConcentratedEnergyToPrimes.W (ConcentratedEnergyToPrimes.point η p.1)
              (ConcentratedEnergyToPrimes.point η p.2) *
              ConcentratedEnergyToPrimes.phase N p *
              (∑ χ ∈ @ConcentratedEnergyToPrimes.prim q ⟨hq⟩, χ (-1 : ZMod q) *
                @ConcentratedEnergyToPrimes.T q ⟨hq⟩ χ (ConcentratedEnergyToPrimes.Rfun q η) η p.1 *
                @ConcentratedEnergyToPrimes.T q ⟨hq⟩ (star χ) (ConcentratedEnergyToPrimes.Rfun q η) η p.2)).re) /
          (2 * Real.pi) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2
      have hq0 : q ≠ 0 := by omega
      have : NeZero q := ⟨hq0⟩
      simp only [dite_eq_right hq0]
      have hzw := (Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedParityEnergyIdentity
        hGRH q N hq3 hN2 (ConcentratedEnergyToPrimes.Rfun q η) η
        (ConcentratedEnergyToPrimes.Rfun_nonneg q hη) hη hη1).2.2
      exact hzw.symm
    rw [mul_assoc, hsum_eq]
    ring
  have hDiff := ConcentratedEnergyToPrimes.spectrum_diff_bound hGRH hη_lo hη1 hN
  have hMass := ConcentratedEnergyToPrimes.actual_mass_bound hGRH hη hη1 hN hEven
  have hLower' : 1 / 6 ≤ ConcentratedEnergyToPrimes.Pmain N +
      (N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) *
        (∑ q ∈ Q, if hq : q = 0 then 0 else
          (∫ p : ℝ × ℝ,
            ConcentratedEnergyToPrimes.W (ConcentratedEnergyToPrimes.point η p.1)
              (ConcentratedEnergyToPrimes.point η p.2) *
              ConcentratedEnergyToPrimes.phase N p *
              (∑ χ ∈ @ConcentratedEnergyToPrimes.prim q ⟨hq⟩, χ (-1 : ZMod q) *
                @ConcentratedEnergyToPrimes.T q ⟨hq⟩ χ (ConcentratedEnergyToPrimes.Rfun q η) η p.1 *
                @ConcentratedEnergyToPrimes.T q ⟨hq⟩ (star χ) (ConcentratedEnergyToPrimes.Rfun q η) η p.2)).re) := by
    rw [← hE_eq]
    exact hLower
  have hmass_gt : 1 / 8 < ConcentratedEnergyToPrimes.mass N := by
    dsimp only at hDiff
    linarith
  exact ConcentratedEnergyToPrimes.extract_primes_from_mass hN hmass_gt
