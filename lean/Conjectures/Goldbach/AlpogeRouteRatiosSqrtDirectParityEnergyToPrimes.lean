import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtZeroWindowParityEnergy
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectActualSpectrumMassBound.Assembly
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Conclusion
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConductor25DeficitAssembly.ActualTail24
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLogDerivativeAnchorBudget
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLogDerivativeAnchorExterior
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtTruncatedZeroExterior.Poisson
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtTruncatedZeroExterior.GBLinnikWeilDigammaSharp
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtTruncatedZeroExterior.GBLinnikMajorAnalyticContourDigammaDiff
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFixedZeroWindowMellinBudget
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtShiftedLogDerivativeMellin
import Conjectures.Goldbach.AlpogeRouteRieszWeightedPrimePowerTail
import Conjectures.Goldbach.AlpogeRouteRieszEndpointWindowUpper

/-!
Assembly of AlpogeRouteRatiosSqrtDirectParityEnergyToPrimes from the verified public modules:
- AlpogeRouteRatiosSqrtZeroWindowParityEnergy (identifies E with the full-plane truncated-zero Mellin integral)
- AlpogeRouteRatiosSqrtDirectActualSpectrumMassBound.Assembly, AlpogeRouteRatiosSqrtPrincipalEndpoint.Conclusion,
  RhSchoenfeldPsi, and AlpogeRouteRatiosSqrtConductor25DeficitAssembly.ActualTail24 (actual spectrum mass bound
  and actual exterior tail under the explicit GRH hypothesis, avoiding extra assumptions)
- AlpogeRouteRatiosSqrtLogDerivativeAnchorBudget (full-plane anchor budget 1/2048)
- AlpogeRouteRatiosSqrtFixedZeroWindowMellinBudget (interior box replacement 1/8192)
- AlpogeRouteRatiosSqrtLogDerivativeAnchorExterior and AlpogeRouteRatiosSqrtTruncatedZeroExterior
  (combined exterior tails totaling at most 5 * 2^(-90) / eta^2 <= 1/32768)
- AlpogeRouteRatiosSqrtShiftedLogDerivativeMellin (full-plane integrability of actual and anchor integrands)
- AlpogeRouteRieszWeightedPrimePowerTail and AlpogeRouteRieszEndpointWindowUpper (prime power and endpoint removal)
-/

namespace DirectParityEnergyToPrimes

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

private def w (x : ℝ) : ℂ := ((Real.exp (20 * (1 - x)) * (sinc x) ^ 2 : ℝ) : ℂ)

private def W (s t : ℂ) : ℂ :=
  Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) /
    Complex.Gamma (s + t + 1) * mellin w (s + t + 1)

private def prim (q : ℕ) [NeZero q] : Finset (DirichletCharacter ℂ q) :=
  Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)

private def H (q : ℕ) : ℝ := 30 * Real.log (2 * (q : ℝ)) + 60

private def U (q : ℕ) (η : ℝ) : ℝ := (2 : ℝ) ^ 47 * Real.sqrt (2 * (q : ℝ)) / η ^ 2

private def Rfun (q : ℕ) (η : ℝ) : ℝ := H q + U q η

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

private lemma boxSet_measurable (q : ℕ) : MeasurableSet (boxSet q) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | |p.1| ≤ H q} :=
    (isClosed_le (continuous_abs.comp continuous_fst) continuous_const).measurableSet
  have h2 : MeasurableSet {p : ℝ × ℝ | |p.2| ≤ H q} :=
    (isClosed_le (continuous_abs.comp continuous_snd) continuous_const).measurableSet
  exact h1.inter h2

private lemma boxSet_compl (q : ℕ) : (boxSet q)ᶜ = outSet q := by
  ext p
  simp only [Set.mem_compl_iff, boxSet, outSet, Set.mem_ofPred_eq, not_and_or, not_le]

private lemma re_integral_comb_le {s : Set (ℝ × ℝ)} {g1 g2 g3 : ℝ × ℝ → ℂ}
    (h1 : Integrable g1) (h2 : Integrable g2) (h3 : Integrable g3) :
    (∫ p : ℝ × ℝ in s, (g1 p - g2 p + g3 p)).re ≤
      (∫ p : ℝ × ℝ in s, ‖g1 p‖) + (∫ p : ℝ × ℝ in s, ‖g2 p‖) + (∫ p : ℝ × ℝ in s, ‖g3 p‖) := by
  have hcomb : IntegrableOn (fun p => ‖g1 p - g2 p + g3 p‖) s :=
    ((h1.sub h2).add h3).norm.integrableOn
  have hsum : IntegrableOn (fun p => ‖g1 p‖ + ‖g2 p‖ + ‖g3 p‖) s :=
    ((h1.norm.add h2.norm).add h3.norm).integrableOn
  calc
    (∫ p : ℝ × ℝ in s, (g1 p - g2 p + g3 p)).re
        ≤ ‖∫ p : ℝ × ℝ in s, (g1 p - g2 p + g3 p)‖ := Complex.re_le_norm _
    _ ≤ ∫ p : ℝ × ℝ in s, ‖g1 p - g2 p + g3 p‖ :=
      MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ p : ℝ × ℝ in s, (‖g1 p‖ + ‖g2 p‖ + ‖g3 p‖) := by
      refine integral_mono hcomb hsum fun p => ?_
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ = (∫ p : ℝ × ℝ in s, ‖g1 p‖) + (∫ p : ℝ × ℝ in s, ‖g2 p‖) + (∫ p : ℝ × ℝ in s, ‖g3 p‖) := by
      have h12 : IntegrableOn (fun p => ‖g1 p‖ + ‖g2 p‖) s :=
        h1.norm.integrableOn.add h2.norm.integrableOn
      rw [integral_add h12 h3.norm.integrableOn,
        integral_add h1.norm.integrableOn h2.norm.integrableOn]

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
      (∑ q ∈ N.divisors.filter (fun q => 25 ≤ q),
        if hq : q = 0 then 0 else
          ∫ p : ℝ × ℝ,
            (N : ℂ) ^ (point η p.1 + point η p.2) *
              W (point η p.1) (point η p.2) *
              @pairs0 q ⟨hq⟩ (point η p.1) (point η p.2)).re /
        ((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2) -
      (1 / 8 + 1 / 32 + 1 / 80) ≤ mass N := by
  have hPrinc := SqrtPrincipalEndpoint.conclusion (Conjectures.Goldbach.RhSchoenfeldPsi (rh_of_grh hGRH))
  have hFin := Cond25ActualTail.finite_actual_budget_of_GRH hGRH
  exact DirectActualMass.assemble hPrinc hFin hGRH η hη hη1 N hN hEven

private lemma actual_exterior_bound (hGRH : GRH) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    {N : ℕ} (hN : 4000000000000000000 ≤ N) :
    (N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) *
      (∑ q ∈ N.divisors.filter (fun q => 25 ≤ q),
        if hq : q = 0 then 0 else
          ∫ p : ℝ × ℝ in outSet q,
            ‖W (point η p.1) (point η p.2) *
              @pairs0 q ⟨hq⟩ (point η p.1) (point η p.2)‖) ≤
      (2 : ℝ) ^ (-90 : ℝ) / η ^ 2 := by
  let Q := N.divisors.filter (fun q => 25 ≤ q)
  let Dset := N.divisors.filter (fun q => 3 ≤ q)
  let F : ℕ → ℝ := fun q =>
    if hq : q = 0 then 0 else
      ∫ p : ℝ × ℝ in outSet q,
        ‖W (point η p.1) (point η p.2) *
          @pairs0 q ⟨hq⟩ (point η p.1) (point η p.2)‖
  have hF_nonneg : ∀ q : ℕ, 0 ≤ F q := by
    intro q
    dsimp only [F]
    split_ifs
    · exact le_rfl
    · exact integral_nonneg fun _ => norm_nonneg _
  have hF : ∀ q ≥ 3, F q ≤ (2 : ℝ) ^ (-94 : ℝ) / ((q : ℝ) ^ 2 * η ^ 2) := by
    intro q hq
    have hne : q ≠ 0 := by omega
    have : NeZero q := ⟨hne⟩
    simp only [F, dite_eq_right hne]
    have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
    have hact := Cond25ActualTail.actual_tail_of_GRH hGRH η hη hη1 q hq
    have heq :
        (∫ p : ℝ × ℝ in outSet q,
          ‖W (point η p.1) (point η p.2) * pairs0 q (point η p.1) (point η p.2)‖) =
        (∫ p : ℝ × ℝ in {p : ℝ × ℝ | H q < |p.1| ∨ H q < |p.2|},
          ‖W (point η p.1) (point η p.2) *
            (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
              χ (-1 : ZMod q) * (deriv χ.LFunction (point η p.1) / χ.LFunction (point η p.1)) *
                (deriv (χ⁻¹).LFunction (point η p.2) / (χ⁻¹).LFunction (point η p.2)))‖) := by
      dsimp only [outSet]
      refine MeasureTheory.integral_congr_ae (.of_forall fun p => ?_)
      simp only [pairs0, prim, D, MulChar.star_eq_inv]
    rw [heq]
    have h1 := (hact.2 (H q) (H_nonneg q)).trans (ShortCutActual.bound (q : ℝ) η hqR hη hη1)
    refine h1.trans ?_
    have h2 : (1 : ℝ) / ((2 : ℝ) ^ 100 * (q : ℝ) ^ 2 * η ^ 2) ≤
        (2 : ℝ) ^ (-94 : ℝ) / ((q : ℝ) ^ 2 * η ^ 2) := by
      rw [show (-94 : ℝ) = -((94 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      have hpos : (0 : ℝ) < (q : ℝ) ^ 2 * η ^ 2 := by positivity
      field_simp [hpos.ne']
      norm_num
    exact h2
  have hsub : Q ⊆ Dset := by
    intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨h1, by omega⟩
  have hsum_le : (∑ q ∈ Q, F q) ≤ ∑ q ∈ Dset, F q :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hF_nonneg q)
  have htot := ShortCutConductor.total N (by omega) hη hη1 F
    (Conjectures.Goldbach.AlpogeRouteWeightedConductorBudget N (by omega) (1 / 2) le_rfl) hF
  have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  have hN0 : 0 < N := by omega
  have hφ : (0 : ℝ) < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hN0
  have hfac : (N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) ≤
      (N : ℝ) ^ (2 * η) / (N.totient : ℝ) := by
    rw [div_mul_eq_div_div]
    exact div_le_self (by positivity) hpi
  have hsum_nn : 0 ≤ ∑ q ∈ Q, F q := Finset.sum_nonneg fun q _ => hF_nonneg q
  calc
    (N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) * (∑ q ∈ Q, F q)
        ≤ (N : ℝ) ^ (2 * η) / (N.totient : ℝ) * (∑ q ∈ Q, F q) :=
      mul_le_mul_of_nonneg_right hfac hsum_nn
    _ ≤ (N : ℝ) ^ (2 * η) / (N.totient : ℝ) * (∑ q ∈ Dset, F q) :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ (2 : ℝ) ^ (-90 : ℝ) / η ^ 2 := htot

private lemma parity_cases {q : ℕ} (χ : DirichletCharacter ℂ q) :
    P q χ = 0 ∨ P q χ = 1 := by
  unfold P
  split_ifs <;> simp

private lemma trunc_arch_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (a y : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 16) :
    ‖(G ((point (5 / 2) y + P q χ) / 2) - G ((point a y + P q χ) / 2)) / 2‖ ≤ 12 := by
  let s := (point a y + P q χ) / 2
  let d := (5 / 2 - a) / 2
  have hs : 1 / 4 ≤ s.re := by
    rcases parity_cases χ with h | h <;> simp [s, point, h, Complex.add_re] <;> linarith
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hd' : d ≤ 5 / 4 := by dsimp [d]; linarith
  have he : (point (5 / 2) y + P q χ) / 2 = s + (d : ℂ) := by
    dsimp [s, d, point]
    push_cast
    ring
  have h := GBLinnikMajorAnalyticContourDigammaDiff.digamma_increment_bound
    (a := 1 / 4) (by norm_num) hs hd
  have hp : 1 / ((1 / 4 : ℝ) * (1 / 4 + d)) ≤ 16 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hpi : Real.pi ^ 2 / 6 ≤ 3 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  rw [he, norm_div]
  change ‖Complex.digamma (s + (d : ℂ)) - Complex.digamma s‖ / ‖(2 : ℂ)‖ ≤ _
  rw [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  linarith only [h, mul_le_mul_of_nonneg_left (add_le_add hp hpi) hd, hd']

set_option maxHeartbeats 1200000 in
private lemma trunc_mass_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (y : ℝ) :
    TruncatedExterior.mass q χ y ≤ 3 + Real.log (2 * (q : ℝ)) / 2 + |y| / 4 := by
  let z := (TruncatedExterior.pt (5 / 2) y + TruncatedExterior.parity χ) / 2
  have hpar : TruncatedExterior.parity χ = 0 ∨ TruncatedExterior.parity χ = 1 := by
    unfold TruncatedExterior.parity
    split_ifs <;> simp
  have hr : 1 / 2 ≤ z.re ∧ z.re ≤ 2 := by
    rcases hpar with h | h <;> norm_num [z, TruncatedExterior.pt, h, Complex.add_re]
  have hi : z.im = y / 2 := by
    rcases hpar with h | h <;> simp [z, TruncatedExterior.pt, h, Complex.add_im, Complex.mul_im]
  have hlog : Real.log (z.re ^ 2 + z.im ^ 2) / 2 ≤ 1 + |y| / 2 := by
    have hpos : 0 < z.re ^ 2 + z.im ^ 2 := by
      nlinarith [sq_nonneg z.im, hr.1, sq_nonneg (z.re - 1 / 2)]
    have hb : z.re ^ 2 + z.im ^ 2 ≤ (2 + |y| / 2) ^ 2 := by
      rw [hi]
      nlinarith [sq_abs y, abs_nonneg y,
        mul_nonneg (sub_nonneg.mpr hr.2) (show 0 ≤ 2 + z.re by linarith [hr.1])]
    have hbase : 0 < 2 + |y| / 2 := by positivity
    have h := Real.log_le_log hpos hb
    rw [Real.log_pow] at h
    linarith [Real.log_le_sub_one_of_pos hbase]
  have hD := GBLinnikWeilDigammaSharp.digamma_re_le hr.1
  have hE := AnchorExterior.anchorEuler χ y
  have hpt : TruncatedExterior.pt (5 / 2) y = (3 : ℂ) + (y : ℂ) * Complex.I := by
    norm_num [TruncatedExterior.pt]
  have hE' := (Complex.re_le_norm _).trans hE
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hqlog : Real.log ((q : ℝ) / Real.pi) ≤ Real.log (2 * (q : ℝ)) := by
    apply Real.log_le_log (by positivity)
    apply (div_le_iff₀ Real.pi_pos).mpr
    nlinarith [mul_nonneg hq.le (sub_nonneg.mpr Real.pi_gt_three.le)]
  unfold TruncatedExterior.mass
  change _ + _ + (Complex.digamma z).re / 2 ≤ _
  rw [← hpt, logDeriv_apply] at hE'
  linarith

private lemma trunc_envelope (hGRH : GRH) {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (R a y : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1 / 16) :
    ‖T q χ R a y‖ ≤
      8 * ((2 + 5 * (3 / 2 - a) + (3 / (2 * a) - 1) * (4 + Real.log (2 * (q : ℝ)) / 2)) +
        ((3 / (2 * a) - 1) / 4) * |y|) := by
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
  let L := Real.log (2 * (q : ℝ))
  let s := 3 / (2 * a) - 1
  have hs : 0 ≤ s := by dsimp [s]; rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
  have h : (5 / 2) / a - 1 ≤ 3 * s := by dsimp [s]; field_simp; linarith
  have hpos : 0 ≤ (5 / 2) / a - 1 := by rw [sub_nonneg, le_div_iff₀ ha]; linarith
  have hB : 0 ≤ 3 + L / 2 + |y| / 4 := by dsimp [L]; positivity
  have hw := TruncatedExterior.restricted_zero_bound hGRH hq χ hp R a y ha (by linarith)
  have hsum := hw.trans (mul_le_mul_of_nonneg_left (trunc_mass_bound χ y) hpos)
  have hmajor := hsum.trans (mul_le_mul_of_nonneg_right h hB)
  have hgamma := trunc_arch_bound χ a y ha ha'
  unfold T
  apply (norm_add_le _ _).trans
  apply (add_le_add hgamma hmajor).trans
  change 12 + 3 * s * (3 + L / 2 + |y| / 4) ≤ 8 * (2 + 5 * (3 / 2 - a) + s * (4 + L / 2) + s / 4 * |y|)
  nlinarith only [hs, ha', mul_nonneg hs hlog, mul_nonneg hs (abs_nonneg y),
    show 0 ≤ s * L from mul_nonneg hs hlog]

private lemma truncated_exterior_bound (hGRH : GRH) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (R : ℕ → ℝ) {N : ℕ} (hN : 4000000000000000000 ≤ N) :
    (N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) *
      (∑ q ∈ N.divisors.filter (fun q => 25 ≤ q),
        if hq : q = 0 then 0 else
          ∫ p : ℝ × ℝ in outSet q,
            ‖W (point η p.1) (point η p.2) *
              (∑ χ ∈ @prim q ⟨hq⟩, χ (-1 : ZMod q) *
                @T q ⟨hq⟩ χ (R q) η p.1 * @T q ⟨hq⟩ (star χ) (R q) η p.2)‖) ≤
      (2 : ℝ) ^ (-90 : ℝ) / η ^ 2 := by
  let coef (q : ℕ) := 2 + 5 * (3 / 2 - η) + (3 / (2 * η) - 1) * (4 + Real.log (2 * (q : ℝ)) / 2)
  let lin := (3 / (2 * η) - 1) / 4
  have htail : ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      (∫ p : ℝ × ℝ in outSet q,
        ‖W (point η p.1) (point η p.2) *
          (∑ χ ∈ prim q, χ (-1 : ZMod q) * T q χ (R q) η p.1 * T q (star χ) (R q) η p.2)‖) ≤
        64 / ((2 : ℝ) ^ 100 * (q : ℝ) ^ 2 * η ^ 2) := by
    intro q _ hq
    have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
    have hL : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
    have hs : 0 ≤ 3 / (2 * η) - 1 := by rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
    have hAB : 0 ≤ (coef q, lin).1 ∧ 0 ≤ (coef q, lin).2 := by
      dsimp only [coef, lin]
      exact ⟨by linarith only [mul_nonneg hs (show 0 ≤ 4 + Real.log (2 * (q : ℝ)) / 2 by linarith), hη1],
        by positivity⟩
    have hcount : (prim q).card ≤ q := by
      have h := Finset.card_le_univ (prim q)
      rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at h
      exact h.trans q.totient_le
    have hdom : ∀ p : ℝ × ℝ,
        ‖W (point η p.1) (point η p.2) *
          (∑ χ ∈ prim q, χ (-1 : ZMod q) * T q χ (R q) η p.1 * T q (star χ) (R q) η p.2)‖ ≤
          (64 * AnchorExterior.amp η * (q : ℝ)) * AnchorExteriorMoment.product AnchorExterior.k (coef q, lin) p := by
      intro p
      let aff (z : ℝ) := coef q + lin * |z|
      have hA (z : ℝ) : 0 ≤ aff z := add_nonneg hAB.1 (mul_nonneg hAB.2 (abs_nonneg _))
      let F := 64 * aff p.1 * aff p.2
      have ht : ‖∑ χ ∈ prim q, χ (-1 : ZMod q) * T q χ (R q) η p.1 * T q (star χ) (R q) η p.2‖ ≤
          (q : ℝ) * F := by
        calc
          _ ≤ ∑ χ ∈ prim q, F := by
            apply (norm_sum_le _ _).trans
            apply Finset.sum_le_sum
            intro χ hχ
            have hp : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
            have hp' : (star χ).IsPrimitive := by rw [MulChar.star_eq_inv]; exact hp.inv
            rw [norm_mul, norm_mul]
            have hmul := mul_le_mul
              ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one (-1 : ZMod q))).trans
                (trunc_envelope hGRH hq χ hp (R q) η p.1 hη hη1))
              (trunc_envelope hGRH hq (star χ) hp' (R q) η p.2 hη hη1)
              (norm_nonneg _) (show 0 ≤ 8 * aff p.1 from mul_nonneg (by norm_num) (hA _))
            exact hmul.trans_eq (by dsimp [F, aff, coef, lin]; ring)
          _ ≤ _ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcount)
            exact mul_nonneg (mul_nonneg (by norm_num) (hA _)) (hA _)
      rw [norm_mul]
      apply (mul_le_mul (AnchorExterior.W_bound η p.1 p.2 hη hη1) ht
        (norm_nonneg _) (by positivity [AnchorExterior.amp_pos η])).trans_eq
      dsimp [AnchorExteriorMoment.product, AnchorExteriorMoment.profile,
        AnchorExteriorMoment.poly, F, aff]
      ring
    let C := 64 * AnchorExterior.amp η * (q : ℝ)
    have hC : 0 ≤ C := by dsimp [C]; positivity [AnchorExterior.amp_pos η]
    have hint := (AnchorExteriorMoment.product_integrable AnchorExterior.k_pos (L := (coef q, lin)) hAB).const_mul C
    calc
      _ ≤ ∫ p in outSet q, C * AnchorExteriorMoment.product AnchorExterior.k (coef q, lin) p :=
        integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hint.integrableOn (.of_forall hdom)
      _ = C * (∫ p in outSet q, AnchorExteriorMoment.product AnchorExterior.k (coef q, lin) p) :=
        integral_const_mul _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_left
          (AnchorExteriorMoment.outside_bound AnchorExterior.k_pos (L := (coef q, lin)) hAB (H_nonneg q)) hC).trans (by
        have h := mul_le_mul_of_nonneg_left (ShortCutActual.bound (q : ℝ) η hqR hη hη1) (by norm_num : (0 : ℝ) ≤ 64)
        change C * (8 * Real.exp (-AnchorExterior.k * H q) *
          AnchorExteriorMoment.tailA AnchorExterior.k (coef q, lin) 0 *
          AnchorExteriorMoment.tailA AnchorExterior.k (coef q, lin) (H q)) ≤ _
        convert h using 1
        · change 64 * AnchorExterior.amp η * (q : ℝ) * (8 * _ * _ * _) =
            64 * (8 * Real.exp 20 * (20 : ℝ) ^ (-2 - 2 * η) * (q : ℝ) *
              Real.exp (-AnchorExterior.k * H q) *
              AnchorExteriorMoment.tailA AnchorExterior.k (coef q, lin) 0 *
              AnchorExteriorMoment.tailA AnchorExterior.k (coef q, lin) (H q))
          unfold AnchorExterior.amp
          ring
        · ring)
  let Q := N.divisors.filter (fun q => 25 ≤ q)
  let C := 64 / ((2 : ℝ) ^ 100 * η ^ 2)
  have hn : 0 ≤ C := by dsimp [C]; positivity
  have hs : (∑ q ∈ Q, if hq : q = 0 then 0 else
      ∫ p : ℝ × ℝ in outSet q,
        ‖W (point η p.1) (point η p.2) *
          (∑ χ ∈ @prim q ⟨hq⟩, χ (-1 : ZMod q) *
            @T q ⟨hq⟩ χ (R q) η p.1 * @T q ⟨hq⟩ (star χ) (R q) η p.2)‖) ≤ C * 2 := by
    calc
      _ ≤ ∑ q ∈ Q, C * ((q : ℝ) ^ 2)⁻¹ := by
        apply Finset.sum_le_sum
        intro q hq
        have hq25 : 25 ≤ q := (Finset.mem_filter.mp hq).2
        have hq0 : q ≠ 0 := by omega
        have : NeZero q := ⟨hq0⟩
        rw [dite_eq_right hq0]
        exact (htail q (by omega)).trans_eq (by dsimp [C]; ring)
      _ = C * ∑ q ∈ Q, ((q : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hn
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => ((q : ℝ) ^ 2)⁻¹)
          (t := N.divisors.filter (fun q => 3 ≤ q)) ?_ (fun _ _ _ => by positivity))
          (ShortCutConductor.inv_sq_sum N (by omega))
        intro q hq
        have hh := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨hh.1, by omega⟩
  apply (mul_le_mul_of_nonneg_left hs (by positivity)).trans
  apply (mul_le_mul_of_nonneg_right (AnchorExterior.normal hN hη1) (by positivity : 0 ≤ C * 2)).trans
  dsimp [C]
  rw [show (-90 : ℝ) = -((90 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  field_simp
  norm_num

private lemma five_ext_le {η : ℝ} (hη_lo : (2 : ℝ) ^ (-24 : ℝ) ≤ η) :
    5 * ((2 : ℝ) ^ (-90 : ℝ) / η ^ 2) ≤ 1 / 32768 := by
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
  have hnum : 5 * (2 : ℝ) ^ (-42 : ℝ) ≤ 1 / 32768 := by
    rw [show (-42 : ℝ) = -((42 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  calc
    5 * ((2 : ℝ) ^ (-90 : ℝ) / η ^ 2)
        ≤ 5 * ((2 : ℝ) ^ (-90 : ℝ) / (2 : ℝ) ^ (-48 : ℝ)) :=
      mul_le_mul_of_nonneg_left hdiv (by norm_num)
    _ = 5 * (2 : ℝ) ^ (-42 : ℝ) := by rw [hpow]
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

set_option maxHeartbeats 1200000 in
private lemma spectrum_diff_bound (hGRH : GRH) {η : ℝ}
    (hη_lo : (2 : ℝ) ^ (-24 : ℝ) ≤ η) (hη1 : η ≤ 1 / 16)
    {N : ℕ} (hN : 4000000000000000000 ≤ N) :
    let Q := N.divisors.filter (fun q => 25 ≤ q)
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
    have hS := (Conjectures.Goldbach.AlpogeRouteRatiosSqrtShiftedLogDerivativeMellin
      hGRH N q hN2 hq η hη hη1 a b ha0 ha1 hb0 hb1).1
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
    exact (Conjectures.Goldbach.AlpogeRouteRatiosSqrtZeroWindowParityEnergy
      hGRH q N hq hN2 (Rfun q η) η (Rfun_nonneg q hη) hη hη1).2.1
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
  -- Full anchor term bound (<= 1/2048)
  let anchorSum : ℂ :=
    (∑ q ∈ Q, if hq : q = 0 then 0 else
      ∫ p : ℝ × ℝ,
        (N : ℂ) ^ (point η p.1 + point η p.2) * W (point η p.1) (point η p.2) *
          (@pairs q ⟨hq⟩ α 0 (point η p.1) (point η p.2) +
            @pairs q ⟨hq⟩ 0 α (point η p.1) (point η p.2) -
            @pairs q ⟨hq⟩ α α (point η p.1) (point η p.2))) /
      (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)
  have hAnchorNorm : ‖anchorSum‖ ≤ 1 / 2048 :=
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtLogDerivativeAnchorBudget hGRH η hη hη1 N hN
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
  -- Pointwise conductor decomposition: E_spec - L_spec
  let boxTerm (q : ℕ) : ℝ :=
    if hq : q = 0 then 0 else
      ∫ p : ℝ × ℝ in boxSet q,
        ‖W (point η p.1) (point η p.2) *
          (∑ χ ∈ @prim q ⟨hq⟩, χ (-1 : ZMod q) *
            (@full q ⟨hq⟩ χ η p.1 * @full q ⟨hq⟩ (star χ) η p.2 -
              @T q ⟨hq⟩ χ (Rfun q η) η p.1 * @T q ⟨hq⟩ (star χ) (Rfun q η) η p.2))‖
  let extTrunc (q : ℕ) : ℝ :=
    if hq : q = 0 then 0 else
      ∫ p : ℝ × ℝ in outSet q,
        ‖W (point η p.1) (point η p.2) *
          (∑ χ ∈ @prim q ⟨hq⟩, χ (-1 : ZMod q) *
            @T q ⟨hq⟩ χ (Rfun q η) η p.1 * @T q ⟨hq⟩ (star χ) (Rfun q η) η p.2)‖
  let extActual (q : ℕ) : ℝ :=
    if hq : q = 0 then 0 else
      ∫ p : ℝ × ℝ in outSet q,
        ‖W (point η p.1) (point η p.2) * @pairs0 q ⟨hq⟩ (point η p.1) (point η p.2)‖
  let extAnchor (q : ℕ) : ℝ :=
    if hq : q = 0 then 0 else
      ∫ p : ℝ × ℝ in outSet q,
        ‖W (point η p.1) (point η p.2) *
          (@pairs q ⟨hq⟩ α 0 (point η p.1) (point η p.2) +
            @pairs q ⟨hq⟩ 0 α (point η p.1) (point η p.2) -
            @pairs q ⟨hq⟩ α α (point η p.1) (point η p.2))‖
  have hper_q : ∀ q ∈ Q,
      (if hq : q = 0 then 0 else (∫ p : ℝ × ℝ, @fTrunc q ⟨hq⟩ p).re) -
        (if hq : q = 0 then 0 else (∫ p : ℝ × ℝ, @fActual q ⟨hq⟩ p).re) ≤
        -(if hq : q = 0 then 0 else (∫ p : ℝ × ℝ, @fAnchor q ⟨hq⟩ p).re) +
          boxTerm q + extTrunc q + extActual q + extAnchor q := by
    intro q hq
    have hq25 : 25 ≤ q := (Finset.mem_filter.mp hq).2
    have hq0 : q ≠ 0 := by omega
    have hq3 : 3 ≤ q := by omega
    have : NeZero q := ⟨hq0⟩
    simp only [dite_eq_right hq0, boxTerm, extTrunc, extActual, extAnchor]
    have hiA := hIntActual q hq3
    have hiAn := hIntAnchor q hq3
    have hiF := hIntFull q hq3
    have hiT := hIntTrunc q hq3
    have hsplit_int :
        (∫ p : ℝ × ℝ, fTrunc q p) - (∫ p : ℝ × ℝ, fActual q p) =
          -(∫ p : ℝ × ℝ, fAnchor q p) +
            (∫ p : ℝ × ℝ in boxSet q, (fTrunc q p - fFull q p)) +
            (∫ p : ℝ × ℝ in outSet q, (fTrunc q p - fActual q p + fAnchor q p)) := by
      have hsub1 : (∫ p : ℝ × ℝ, fTrunc q p) - (∫ p : ℝ × ℝ, fFull q p) =
          ∫ p : ℝ × ℝ, (fTrunc q p - fFull q p) := (integral_sub hiT hiF).symm
      have hF_int : (∫ p : ℝ × ℝ, fFull q p) = (∫ p : ℝ × ℝ, fActual q p) - (∫ p : ℝ × ℝ, fAnchor q p) := by
        rw [hFull_eq q]
        exact integral_sub hiA hiAn
      have hcomp := integral_add_compl (boxSet_measurable q) (hiT.sub hiF)
      rw [boxSet_compl q] at hcomp
      have hout_eq :
          (∫ p : ℝ × ℝ in outSet q, (fTrunc q - fFull q) p) =
            ∫ p : ℝ × ℝ in outSet q, (fTrunc q p - fActual q p + fAnchor q p) := by
        congr 1
        funext p
        rw [Pi.sub_apply, hFull_eq q, Pi.sub_apply]
        ring
      have hbox_eq :
          (∫ p : ℝ × ℝ in boxSet q, (fTrunc q - fFull q) p) =
            ∫ p : ℝ × ℝ in boxSet q, (fTrunc q p - fFull q p) := rfl
      rw [hbox_eq, hout_eq] at hcomp
      have hdiff_eq : (∫ p : ℝ × ℝ, (fTrunc q - fFull q) p) =
          (∫ p : ℝ × ℝ, fTrunc q p) - (∫ p : ℝ × ℝ, fFull q p) := integral_sub hiT hiF
      rw [hdiff_eq, hF_int] at hcomp
      linear_combination -hcomp
    have hre_split :
        (∫ p : ℝ × ℝ, fTrunc q p).re - (∫ p : ℝ × ℝ, fActual q p).re =
          -(∫ p : ℝ × ℝ, fAnchor q p).re +
            (∫ p : ℝ × ℝ in boxSet q, (fTrunc q p - fFull q p)).re +
            (∫ p : ℝ × ℝ in outSet q, (fTrunc q p - fActual q p + fAnchor q p)).re := by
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
    have hout_le :
        (∫ p : ℝ × ℝ in outSet q, (fTrunc q p - fActual q p + fAnchor q p)).re ≤
          (∫ p : ℝ × ℝ in outSet q,
            ‖W (point η p.1) (point η p.2) *
              (∑ χ ∈ prim q, χ (-1 : ZMod q) *
                T q χ (Rfun q η) η p.1 * T q (star χ) (Rfun q η) η p.2)‖) +
          (∫ p : ℝ × ℝ in outSet q,
            ‖W (point η p.1) (point η p.2) * pairs0 q (point η p.1) (point η p.2)‖) +
          (∫ p : ℝ × ℝ in outSet q,
            ‖W (point η p.1) (point η p.2) *
              (pairs q α 0 (point η p.1) (point η p.2) +
                pairs q 0 α (point η p.1) (point η p.2) -
                pairs q α α (point η p.1) (point η p.2))‖) := by
      have hnT : ∀ p, ‖fTrunc q p‖ =
          ‖W (point η p.1) (point η p.2) *
            (∑ χ ∈ prim q, χ (-1 : ZMod q) *
              T q χ (Rfun q η) η p.1 * T q (star χ) (Rfun q η) η p.2)‖ := by
        intro p
        dsimp only [fTrunc]
        rw [show W (point η p.1) (point η p.2) * phase N p *
            (∑ χ ∈ prim q, χ (-1 : ZMod q) * T q χ (Rfun q η) η p.1 * T q (star χ) (Rfun q η) η p.2) =
            phase N p * (W (point η p.1) (point η p.2) *
            (∑ χ ∈ prim q, χ (-1 : ZMod q) * T q χ (Rfun q η) η p.1 * T q (star χ) (Rfun q η) η p.2)) by ring]
        rw [norm_mul, norm_phase, one_mul]
      have hnA : ∀ p, ‖fActual q p‖ =
          ‖W (point η p.1) (point η p.2) * pairs0 q (point η p.1) (point η p.2)‖ := by
        intro p
        dsimp only [fActual]
        rw [show W (point η p.1) (point η p.2) * phase N p * pairs0 q (point η p.1) (point η p.2) =
            phase N p * (W (point η p.1) (point η p.2) * pairs0 q (point η p.1) (point η p.2)) by ring]
        rw [norm_mul, norm_phase, one_mul]
      have hnAn : ∀ p, ‖fAnchor q p‖ =
          ‖W (point η p.1) (point η p.2) *
            (pairs q α 0 (point η p.1) (point η p.2) +
              pairs q 0 α (point η p.1) (point η p.2) -
              pairs q α α (point η p.1) (point η p.2))‖ := by
        intro p
        dsimp only [fAnchor]
        rw [show W (point η p.1) (point η p.2) * phase N p *
            (pairs q α 0 (point η p.1) (point η p.2) +
              pairs q 0 α (point η p.1) (point η p.2) -
              pairs q α α (point η p.1) (point η p.2)) =
            phase N p * (W (point η p.1) (point η p.2) *
            (pairs q α 0 (point η p.1) (point η p.2) +
              pairs q 0 α (point η p.1) (point η p.2) -
              pairs q α α (point η p.1) (point η p.2))) by ring]
        rw [norm_mul, norm_phase, one_mul]
      have hcomb := re_integral_comb_le (s := outSet q) hiT hiA hiAn
      have heqT : (∫ p : ℝ × ℝ in outSet q, ‖fTrunc q p‖) =
          ∫ p : ℝ × ℝ in outSet q,
            ‖W (point η p.1) (point η p.2) *
              (∑ χ ∈ prim q, χ (-1 : ZMod q) *
                T q χ (Rfun q η) η p.1 * T q (star χ) (Rfun q η) η p.2)‖ :=
        MeasureTheory.integral_congr_ae (.of_forall hnT)
      have heqA : (∫ p : ℝ × ℝ in outSet q, ‖fActual q p‖) =
          ∫ p : ℝ × ℝ in outSet q,
            ‖W (point η p.1) (point η p.2) * pairs0 q (point η p.1) (point η p.2)‖ :=
        MeasureTheory.integral_congr_ae (.of_forall hnA)
      have heqAn : (∫ p : ℝ × ℝ in outSet q, ‖fAnchor q p‖) =
          ∫ p : ℝ × ℝ in outSet q,
            ‖W (point η p.1) (point η p.2) *
              (pairs q α 0 (point η p.1) (point η p.2) +
                pairs q 0 α (point η p.1) (point η p.2) -
                pairs q α α (point η p.1) (point η p.2))‖ :=
        MeasureTheory.integral_congr_ae (.of_forall hnAn)
      linarith
    linarith
  have hsum_per_q := Finset.sum_le_sum hper_q
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum_per_q
  have hdiff_le :
      E_spec - L_spec ≤
        -anchorSum.re + scale * (∑ q ∈ Q, boxTerm q) +
          scale * (∑ q ∈ Q, extTrunc q) + scale * (∑ q ∈ Q, extActual q) +
          scale * (∑ q ∈ Q, extAnchor q) := by
    have hE_eq : E_spec =
        scale * (∑ q ∈ Q, if hq : q = 0 then 0 else (∫ p : ℝ × ℝ, @fTrunc q ⟨hq⟩ p).re) := rfl
    rw [hE_eq, hL_eq, hAnchorRe]
    have hmul := mul_le_mul_of_nonneg_left hsum_per_q hscale_pos.le
    linarith
  have hBoxBound : scale * (∑ q ∈ Q, boxTerm q) ≤ 1 / 8192 :=
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtFixedZeroWindowMellinBudget hGRH η hη hη1 N hN
  have hExtTruncBound : scale * (∑ q ∈ Q, extTrunc q) ≤ (2 : ℝ) ^ (-90 : ℝ) / η ^ 2 :=
    truncated_exterior_bound hGRH hη hη1 (fun q => Rfun q η) hN
  have hExtActualBound : scale * (∑ q ∈ Q, extActual q) ≤ (2 : ℝ) ^ (-90 : ℝ) / η ^ 2 :=
    actual_exterior_bound hGRH hη hη1 hN
  have hExtAnchorBound : scale * (∑ q ∈ Q, extAnchor q) ≤ 3 * (2 : ℝ) ^ (-90 : ℝ) / η ^ 2 :=
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtLogDerivativeAnchorExterior hGRH η hη hη1 N hN
  have hExtTotal :
      scale * (∑ q ∈ Q, extTrunc q) + scale * (∑ q ∈ Q, extActual q) +
        scale * (∑ q ∈ Q, extAnchor q) ≤ 1 / 32768 := by
    have hfive := five_ext_le hη_lo
    rw [mul_div_assoc] at hExtAnchorBound
    linarith
  linarith

end
end DirectParityEnergyToPrimes

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityEnergyToPrimes : (by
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
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let J := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (R η θ : ℝ) =>
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        let x := Real.exp u/(N : ℝ)
        B q χ R η u *
          ((x^(1+η) : ℝ) : ℂ) *
          Complex.exp ((-20+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(x : ℂ))
    let prim := fun (q : ℕ) [NeZero q] =>
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let Pmain := fun N : ℕ =>
      (Real.pi/8)*(N : ℝ)/(N.totient : ℝ)*
        (∫ u : ℝ in Set.Ioi (0 : ℝ), u^2*(w u).re)
    let R := fun (q : ℕ) (η : ℝ) =>
      30*Real.log (2*(q : ℝ))+60+(2 : ℝ)^47*Real.sqrt (2*(q : ℝ))/η^2
    let term := fun (N q : ℕ) [NeZero q] (η : ℝ) =>
      ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1,
        (1-|θ|)*∑ χ ∈ prim q,
          let x := Complex.exp (-((Real.pi*θ : ℝ) : ℂ)*Complex.I)*J q N χ (R q η) η θ
          let y := Complex.exp (((Real.pi*θ : ℝ) : ℂ)*Complex.I)*J q N χ (R q η) η (-θ)
          (χ (-1 : ZMod q)).re*(‖x+y‖^2-‖x-y‖^2)
    let E := fun (N : ℕ) (η : ℝ) =>
      (N : ℝ)^(2*η)/(N.totient : ℝ)*(Real.exp 20/4)*
        (∑ q ∈ N.divisors.filter (fun q => 25 ≤ q),
          if hq : q = 0 then 0 else @term N q ⟨hq⟩ η)
    GRH → ∀ η : ℝ, (2 : ℝ)^(-24 : ℝ) ≤ η → η ≤ 1/16 →
      ∀ N : ℕ, 4000000000000000000 ≤ N → Even N →
        19/64 ≤ Pmain N+E N η →
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N ∧
          (N : ℝ)^(3/5 : ℝ) < (p : ℝ) ∧ (N : ℝ)^(3/5 : ℝ) < (q : ℝ)) := by
  classical
  intro _GRH _point _G _P _M _D _K _m _Z _B _T _sinc _w _W _J _prim _Pmain _R _term _E
    hGRH η hη_lo hη1 N hN hEven hLower
  have hη : 0 < η := lt_of_lt_of_le (by positivity) hη_lo
  have hN2 : 2 ≤ N := by omega
  let Q := N.divisors.filter (fun q => 25 ≤ q)
  have hE_eq :
      _E N η =
      (N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) *
        (∑ q ∈ Q, if hq : q = 0 then 0 else
          (∫ p : ℝ × ℝ,
            DirectParityEnergyToPrimes.W (DirectParityEnergyToPrimes.point η p.1)
              (DirectParityEnergyToPrimes.point η p.2) *
              DirectParityEnergyToPrimes.phase N p *
              (∑ χ ∈ @DirectParityEnergyToPrimes.prim q ⟨hq⟩, χ (-1 : ZMod q) *
                @DirectParityEnergyToPrimes.T q ⟨hq⟩ χ (DirectParityEnergyToPrimes.Rfun q η) η p.1 *
                @DirectParityEnergyToPrimes.T q ⟨hq⟩ (star χ) (DirectParityEnergyToPrimes.Rfun q η) η p.2)).re) := by
    dsimp only [_E]
    change (N : ℝ) ^ (2 * η) / (N.totient : ℝ) * (Real.exp 20 / 4) *
        (∑ q ∈ Q, if hq : q = 0 then 0 else @_term N q ⟨hq⟩ η) = _
    have hsum_eq :
        (Real.exp 20 / 4) * (∑ q ∈ Q, if hq : q = 0 then 0 else @_term N q ⟨hq⟩ η) =
        (∑ q ∈ Q, if hq : q = 0 then 0 else
          (∫ p : ℝ × ℝ,
            DirectParityEnergyToPrimes.W (DirectParityEnergyToPrimes.point η p.1)
              (DirectParityEnergyToPrimes.point η p.2) *
              DirectParityEnergyToPrimes.phase N p *
              (∑ χ ∈ @DirectParityEnergyToPrimes.prim q ⟨hq⟩, χ (-1 : ZMod q) *
                @DirectParityEnergyToPrimes.T q ⟨hq⟩ χ (DirectParityEnergyToPrimes.Rfun q η) η p.1 *
                @DirectParityEnergyToPrimes.T q ⟨hq⟩ (star χ) (DirectParityEnergyToPrimes.Rfun q η) η p.2)).re) /
          (2 * Real.pi) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq25 : 25 ≤ q := (Finset.mem_filter.mp hq).2
      have hq0 : q ≠ 0 := by omega
      have hq3 : 3 ≤ q := by omega
      have : NeZero q := ⟨hq0⟩
      simp only [dite_eq_right hq0]
      have hzw := (Conjectures.Goldbach.AlpogeRouteRatiosSqrtZeroWindowParityEnergy
        hGRH q N hq3 hN2 (DirectParityEnergyToPrimes.Rfun q η) η
        (DirectParityEnergyToPrimes.Rfun_nonneg q hη) hη hη1).2.2.2
      exact hzw.symm
    rw [mul_assoc, hsum_eq]
    ring
  have hDiff := DirectParityEnergyToPrimes.spectrum_diff_bound hGRH hη_lo hη1 hN
  have hMass := DirectParityEnergyToPrimes.actual_mass_bound hGRH hη hη1 hN hEven
  have hLower' : 19 / 64 ≤ DirectParityEnergyToPrimes.Pmain N +
      (N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) *
        (∑ q ∈ Q, if hq : q = 0 then 0 else
          (∫ p : ℝ × ℝ,
            DirectParityEnergyToPrimes.W (DirectParityEnergyToPrimes.point η p.1)
              (DirectParityEnergyToPrimes.point η p.2) *
              DirectParityEnergyToPrimes.phase N p *
              (∑ χ ∈ @DirectParityEnergyToPrimes.prim q ⟨hq⟩, χ (-1 : ZMod q) *
                @DirectParityEnergyToPrimes.T q ⟨hq⟩ χ (DirectParityEnergyToPrimes.Rfun q η) η p.1 *
                @DirectParityEnergyToPrimes.T q ⟨hq⟩ (star χ) (DirectParityEnergyToPrimes.Rfun q η) η p.2)).re) := by
    rw [← hE_eq]
    exact hLower
  have hmass_gt : 1 / 8 < DirectParityEnergyToPrimes.mass N := by
    dsimp only at hDiff
    linarith
  exact DirectParityEnergyToPrimes.extract_primes_from_mass hN hmass_gt
