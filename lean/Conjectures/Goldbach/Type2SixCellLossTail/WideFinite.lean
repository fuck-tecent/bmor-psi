import Conjectures.Goldbach.FrontierGrhMediumZones

/- The per-denominator estimate is due to the FrontierGrhMediumZones contributors.
   Adapted from that module, replacing the inner cutoff by zero to cover the
   entire frozen wide arc, including the principal arc. -/

section

open Filter Finset MeasureTheory
open scoped Interval Topology Classical

namespace SixCellWideModel

open GoldbachFourthMoment (phase primeSum primeWeight)
open GoldbachGRHBudget (narrow cutoff width)
open GoldbachGRHArcs (cap center centers cell radius)
open GoldbachGRHModel (model model_continuous)
open GoldbachGRHWindow (additiveModel)
open GoldbachGRHAnalytic (errorCoeff shifted_error_eq)
open GoldbachWindow (poly)

noncomputable def integrand (n : ℕ) (t : ℝ) : ℂ := primeSum n t ^ 2 * phase (-(n:ℝ)*t)

noncomputable def signedModel (n : ℕ) : ℂ :=
  ∑ i ∈ centers (cutoff n), ∫ t in cell n 0 (width n) i,
    model n i t ^ 2 * phase (-(n:ℝ)*t)

private theorem eventual_cell_l2 (hGRH : Goldbach.GRH) :
    ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ centers (cutoff n), ∫ t in cell n 0 (width n) i,
        ‖primeSum n t - model n i t‖^2) ≤ (n:ℝ)^(5/6:ℝ) := by
  obtain ⟨C,hC,hfreq⟩ := GoldbachGRHAnalytic.per_denominator_energy hGRH
  have hC₁ : 0 < 6*C := by positivity
  filter_upwards [GoldbachGRHBudget.eventual_geometry,
    GoldbachGRHBudget.eventually_wide_energy (6*C) hC₁] with n hgeo hlarge
  obtain ⟨hn,hQ,hQU,hUn,hHn,_⟩ := hgeo
  have hUH := GoldbachGRHBudget.width_ge_cutoff n hQ
  have hU₀ : 1 ≤ cutoff n := hQ.trans hQU
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n:ℝ) := by linarith
  have hH : 0 < width n := hU₀.trans hUH
  have hHnR : 24 * (width n:ℝ) ≤ (n:ℝ) := by exact_mod_cast hHn
  have hlog : (1/2:ℝ) ≤ Real.log (n:ℝ) := by
    have ht := Real.log_le_log (by norm_num : 0<(2:ℝ)) hnR
    linarith [Real.log_two_gt_d9]
  let L := Real.log (n:ℝ)
  let D (i : ℕ × ℕ) := ∫ t in cell n 0 (width n) i, ‖primeSum n t - model n i t‖^2
  have hq (q : ℕ) (hq : q ∈ Icc 1 (cutoff n)) :
      (∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q), D (q,a)) ≤
        2*C*(width n:ℝ)^2/(q:ℝ)*L^4 := by
    obtain ⟨hq1,hqU⟩ := Finset.mem_Icc.mp hq
    let : NeZero q := ⟨(show 0<q by omega).ne'⟩
    have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq1
    have hqpos : 0 < (q:ℝ) := by linarith
    let r := radius n (width n) q
    have hr : 0 < r := by unfold r radius; positivity
    have hr₁ : r ≤ 1/24 := by
      apply (div_le_iff₀ (by positivity : 0<(q:ℝ)*(n:ℝ))).2
      have hqn := mul_le_mul_of_nonneg_right hqR hnpos.le
      nlinarith only [hqn,hHnR]
    have hr₂ : 1 ≤ ((n+1:ℕ):ℝ)*r := by
      have hqH : (q:ℝ) ≤ (width n:ℝ) := by exact_mod_cast hqU.trans hUH
      have hprod := mul_le_mul_of_nonneg_right hqH hnpos.le
      have hnon : 0 ≤ (width n:ℝ) := by positivity
      dsimp only [r, radius]
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (by positivity : 0<(q:ℝ)*(n:ℝ))).2
      push_cast
      nlinarith only [hprod,hnon]
    let E (a : ZMod q) := ∫ β in (-r)..r, ‖poly (n+1) (errorCoeff a) β‖^2
    have hE (a : ZMod q) : 0 ≤ E a :=
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => by positivity)
    have hcell (a : ℕ) (ha : a ∈ (range (q+1)).filter (fun a => a.Coprime q)) :
        D (q,a) ≤ E (a : ZMod q) := by
      have hunit := (ZMod.isUnit_iff_coprime a q).2 (Finset.mem_filter.mp ha).2
      let G (β : ℝ) := ‖poly (n+1) (errorCoeff (a : ZMod q)) β‖^2
      have hGc : Continuous G := by unfold G poly phase; fun_prop
      have hG₀ (t : ℝ) : 0 ≤ G t := by unfold G; positivity
      have ht (t : ℝ) : G (t - center (q,a)) = ‖primeSum n t - model n (q,a) t‖^2 := by
        unfold G
        rw [shifted_error_eq]
        rw [GoldbachGRHWindow.additiveModel_eq_moebius _ hunit]
        unfold model
        change ‖primeSum n ((a:ℝ)/q + (t-center (q,a))) -
          (ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ) *
             GoldbachGRHKernel.kernel n (t-center (q,a))‖^2 =
          ‖primeSum n t -
          (ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ) *
             GoldbachGRHKernel.kernel n (t-center (q,a))‖^2
        have ha' : ((a:ℝ)/q) + (t-center (q,a)) = t := by unfold center; ring
        rw [ha']
      have hc := GoldbachGRHArcTransport.cell_l2_le n 0 (width n) (q,a) G hGc hG₀
      simpa only [ht, D, G, E, r] using hc
    calc
      _ ≤ ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q), E (a : ZMod q) :=
        Finset.sum_le_sum hcell
      _ ≤ 2*(∑ a : ZMod q, E a) := GoldbachGRHArcs.sum_numerators_le_real q E hE
      _ ≤ 2*(C*(width n:ℝ)^2/(q:ℝ)*L^4) :=
        mul_le_mul_of_nonneg_left (hfreq n q (width n) hn (hqU.trans hUn) hr hr₁ hr₂)
          (by norm_num)
      _ = _ := by ring
  have hlogU : Real.log (cutoff n:ℝ) ≤ L := Real.log_le_log
    (by exact_mod_cast (show 0 < cutoff n by omega)) (by exact_mod_cast hUn)
  have hhar : (∑ q ∈ Icc 1 (cutoff n), 1/(q:ℝ)) ≤ 3*L := by
    have ht := GoldbachGRHBudget.harmonic_le (cutoff n)
    change (1/2:ℝ) ≤ L at hlog
    linarith
  have hscale : 0 ≤ 2*C*(width n:ℝ)^2*L^4 := by dsimp [L]; positivity
  calc
    (∑ i ∈ centers (cutoff n), D i) =
       ∑ q ∈ Icc 1 (cutoff n), ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q), D (q,a) :=
      GoldbachGRHArcs.sum_centers_eq (cutoff n) D
    _ ≤ ∑ q ∈ Icc 1 (cutoff n), 2*C*(width n:ℝ)^2/(q:ℝ)*L^4 :=
      Finset.sum_le_sum hq
    _ = (2*C*(width n:ℝ)^2*L^4)*(∑ q ∈ Icc 1 (cutoff n), 1/(q:ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ ≤ (2*C*(width n:ℝ)^2*L^4)*(3*L) := mul_le_mul_of_nonneg_left hhar hscale
    _ = (6*C)*(width n:ℝ)^2*L^5 := by ring
    _ ≤ _ := hlarge

theorem eventual_signed_model_error (hGRH : Goldbach.GRH) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖(∫ t in (0:ℝ)..1, (cap n (cutoff n) (width n) \ cap n 0 0).indicator (integrand n) t) - signedModel n‖ ≤ ε*(n:ℝ) := by
  filter_upwards [GoldbachGRHBudget.eventual_geometry, eventual_cell_l2 hGRH,
    GoldbachGRHYoungBudget.eventually_young_budget ε hε] with n hgeo hErr hYoung
  obtain ⟨hn,hQ,hQU,_,_,hbudget⟩ := hgeo
  obtain ⟨hη,hYoung⟩ := hYoung

  let η := (n:ℝ)^(-1/12:ℝ)
  let osc (t : ℝ) := phase (-(n:ℝ)*t)
  have hOsc : Continuous osc := by unfold osc phase; fun_prop
  have hS : Continuous (primeSum n) := by unfold primeSum phase; fun_prop
  have hF : Continuous (integrand n) := (hS.pow 2).mul hOsc
  rw [GoldbachGRHArcs.integrate_difference_eq_sum (Nat.zero_le _) (Nat.zero_le _) hbudget _ hF,
    signedModel, ← Finset.sum_sub_distrib]
  have hsplit (i : ℕ × ℕ) :
      (∫ t in cell n 0 (width n) i, integrand n t) -
        (∫ t in cell n 0 (width n) i, model n i t ^ 2 * osc t) =
      ∫ t in cell n 0 (width n) i, (primeSum n t ^ 2 - model n i t ^ 2) * osc t := by
    have hpart : cell n 0 (width n) i ⊆ Set.Ioc (0:ℝ) 1 :=
      Set.inter_subset_right
    have h₁ : IntegrableOn (integrand n) (cell n 0 (width n) i) volume :=
      (hF.intervalIntegrable 0 1).1.mono_set hpart
    have hm : Continuous (fun t => model n i t ^ 2 * osc t) :=
      ((model_continuous n i).pow 2).mul hOsc
    have h₂ : IntegrableOn (fun t => model n i t ^ 2 * osc t)
        (cell n 0 (width n) i) volume :=
      (hm.intervalIntegrable 0 1).1.mono_set hpart
    rw [← integral_sub h₁ h₂]
    simp [integrand, osc, sub_mul]
  dsimp only [osc] at hsplit
  simp_rw [hsplit]
  apply (norm_sum_le _ _).trans
  apply (GoldbachGRHWindowEnergy.sum_setIntegral_square_difference_le
    (centers (cutoff n)) (cell n 0 (width n))
    (fun i _ => GoldbachGRHArcs.measurable_cell _ _ _ i)
    (fun _ _ => Set.inter_subset_right) (GoldbachGRHArcs.cell_disjoint hbudget)
    (primeSum n) (model n) osc hS (fun i _ => model_continuous n i) hOsc
    (fun t => le_of_eq (Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (-(n:ℝ)*t)))) hη).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hErr (by positivity : 0≤1+1/η))
    (mul_le_mul_of_nonneg_left (GoldbachGRHAnalytic.prime_sum_energy_le n hn) hη.le)).trans
  simpa only [η, mul_assoc] using hYoung

theorem wide_model_approximation (hGRH : Goldbach.GRH) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖(∫ t in (0:ℝ)..1, (cap n (cutoff n) (width n)).indicator (integrand n) t) -
        signedModel n‖ ≤ ε * (n : ℝ) := by
  have hEmpty (n : ℕ) : cap n 0 0 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro t ⟨q, a, hlo, hhi, _⟩
    omega
  simpa only [hEmpty, Set.sdiff_empty] using eventual_signed_model_error hGRH ε hε

end SixCellWideModel
end


namespace SixCellWideModel
open Finset
open GoldbachExplicitModeledMajor (coefficient)
/-- The absolute first moment from FrontierGrhMediumZones controls the
    replacement of the truncated kernel mass by its full-circle mass. -/
theorem wide_mass_error (n U : ℕ) (m : ℕ → ℝ) (full d : ℝ) (hd : 0 ≤ d)
    (hm : ∀ q ∈ Icc 1 U, |m q - full| ≤ d * (q : ℝ)) :
    |(∑ q ∈ Icc 1 U, (coefficient q n).re * m q) -
      (∑ q ∈ Icc 1 U, (coefficient q n).re) * full|
      ≤ d * (BandTail.universal * (U : ℝ)) := by
  rw [sum_mul, ← sum_sub_distrib]
  calc
    _ ≤ ∑ q ∈ Icc 1 U, |(coefficient q n).re * m q - (coefficient q n).re * full| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Icc 1 U, d * |BandTail.F n q| := by
      apply sum_le_sum
      intro q hq
      have hq0 := (mem_Icc.mp hq).1
      have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq0
      rw [← mul_sub, abs_mul, GoldbachGRHSignedModel.coefficient_re_eq n q hq0,
        abs_div, abs_of_pos hqR]
      calc
        _ ≤ (|BandTail.F n q| / (q : ℝ)) * (d * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left (hm q hq) (by positivity)
        _ = _ := by field_simp
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (GoldbachGRHSignedModel.absolute_prefix_le n U) hd

theorem wide_kernel_truncation {n U H : ℕ} (hn : 0 < n) (hH : 0 < H)
    (hwidth : 2 * H ≤ n) :
    |(∑ q ∈ Icc 1 U, (coefficient q n).re *
        GoldbachGRHKernel.mass n (GoldbachGRHArcs.radius n H q)) -
      (∑ q ∈ Icc 1 U, (coefficient q n).re) * ((n : ℝ) + 1)|
      ≤ ((n : ℝ) / (2 * (H : ℝ))) * (BandTail.universal * (U : ℝ)) := by
  apply wide_mass_error _ _ _ _ _ (by positivity)
  intro q hq
  have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqR : 0 < (q : ℝ) := by linarith
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hHR : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  have hr : 0 < GoldbachGRHArcs.radius n H q := by
    unfold GoldbachGRHArcs.radius
    positivity
  have hhalf : GoldbachGRHArcs.radius n H q ≤ 1 / 2 := by
    unfold GoldbachGRHArcs.radius
    apply (div_le_iff₀ (mul_pos hqR hnR)).2
    have hwidthR : 2 * (H : ℝ) ≤ n := by exact_mod_cast hwidth
    nlinarith only [hwidthR, mul_le_mul_of_nonneg_right hq1R hnR.le]
  obtain ⟨hpos, htail⟩ := GoldbachGRHKernel.mass_loss n hr hhalf
  rw [abs_sub_comm, abs_of_nonneg hpos]
  apply htail.trans_eq
  unfold GoldbachGRHArcs.radius
  field_simp

open Filter MeasureTheory GoldbachGRHBudget GoldbachGRHArcs
open scoped Interval Topology Classical

noncomputable def trunc (n : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 (cutoff n), (coefficient q n).re

private theorem narrow_grows (m : ℕ) : ∀ᶠ n : ℕ in atTop, m ≤ narrow n := by
  filter_upwards [eventually_ge_atTop (2^m : ℕ)] with n hn
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) (hn.trans (by omega : n ≤ n+2))
  have h₁ : 1 ≤ Nat.log 2 (n+2) := Nat.log_pos (by decide) (by omega)
  have h₂ := Nat.mul_le_mul_left (Nat.log 2 (n+2)) h₁
  exact h.trans (by simpa [narrow, pow_two] using h₂)

theorem integral_near_finite_series (hGRH : Goldbach.GRH) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      |(∫ t in (0:ℝ)..1, (cap n (cutoff n) (width n)).indicator (integrand n) t).re -
        trunc n * ((n : ℝ) + 1)| ≤ ε * (n : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (BandTail.universal / ε)
  filter_upwards [wide_model_approximation hGRH (ε/2) (by positivity),
    eventual_geometry, narrow_grows M] with n happ hgeom hMN
  obtain ⟨hn, hQ, hQU, _, hHn, _⟩ := hgeom
  have hU := hQ.trans hQU
  have hH := hU.trans (width_ge_cutoff n hQ)
  have hK := wide_kernel_truncation (U := cutoff n) (by omega : 0 < n) hH
    (by omega : 2 * width n ≤ n)
  have heq : (signedModel n).re =
      ∑ q ∈ Icc 1 (cutoff n), (coefficient q n).re *
        GoldbachGRHKernel.mass n (radius n (width n) q) := by
    rw [signedModel, GoldbachGRHModelAssembly.sum_cell_model_re hU (Nat.zero_le _) (by omega)]
    apply sum_congr rfl
    intro q hq
    have hq0 : ¬q ≤ 0 := by have := (mem_Icc.mp hq).1; omega
    simp [GoldbachGRHModelAssembly.massDifference, hq0]
  have hU' : 0 < (cutoff n : ℝ) := Nat.cast_pos.mpr hU
  have hQ' : 0 < (narrow n : ℝ) := Nat.cast_pos.mpr hQ
  have hc : BandTail.universal ≤ (narrow n : ℝ) * ε :=
    (div_le_iff₀ hε).mp (hM.trans (by exact_mod_cast hMN))
  have hcost : (n : ℝ) / (2 * (width n : ℝ)) * (BandTail.universal * (cutoff n : ℝ)) ≤
      (ε/2) * n := by
    have hconst : BandTail.universal / (512 * (narrow n : ℝ)) ≤ ε/2 := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith only [hc, mul_pos hQ' hε]
    calc
      _ = BandTail.universal / (512 * (narrow n : ℝ)) * n := by
        unfold width
        push_cast
        field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hconst (Nat.cast_nonneg n)
  have hfinite : |(signedModel n).re - trunc n * ((n : ℝ) + 1)| ≤ ε / 2 * n := by
    rw [heq, trunc]
    exact hK.trans hcost
  have hre := (Complex.abs_re_le_norm _).trans happ
  rw [Complex.sub_re] at hre
  calc
    _ ≤ _ := abs_sub_le _ (signedModel n).re _
    _ ≤ ε / 2 * (n : ℝ) + ε / 2 * n := add_le_add hre hfinite
    _ = _ := by ring

end SixCellWideModel
