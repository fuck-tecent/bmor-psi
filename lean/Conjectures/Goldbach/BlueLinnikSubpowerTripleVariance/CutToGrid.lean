import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.LengthReduction
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AlignedSpectrum
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.IterateKernel
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ShiftMoment
import Mathlib

/- FiberMinorLocal -/
section

/-!
Local estimates for the conditional spectrum. Adapted from LongBadLocal of this
development, keeping the same stepped estimate and major-arc principal parts.
Unlike the long-range proof there is no lower logarithmic cutoff on L.
-/

namespace GBLin.Pressure.Minor
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
open LongArc
open scoped Classical

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem decomp (N q : ℕ) (t : ℝ) : SΛ N t = LinnikK3Outside.SteppedVariance.E N q t + sharpSum N (model q) t := by
  unfold SΛ LinnikK3Outside.SteppedVariance.E sharpSum errorCoeff
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [Complex.ofReal_sub, sub_mul, sub_add_cancel]

private theorem sum_three (x y z : ℂ) :
    ‖x + y + z‖ ^ 2 ≤ 4 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
    (add_le_add_left (norm_add_le x y) ‖z‖)) 2).trans ?_
  nlinarith only [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ + ‖y‖ - ‖z‖),
    sq_nonneg ‖z‖]

private theorem excess_point {N q : ℕ} (hq : q ∈ Q N) (hqq : (q:ℝ)^2 ≤ (N:ℝ))
    {a : ℤ} (ha : a.natAbs.Coprime q) {t : ℝ} (ht : |t - (a:ℝ)/q| ≤ 1/(2*(q:ℝ))) :
    excess N t ≤ 4 * ‖LinnikK3Outside.SteppedVariance.E N q t‖^2 + 256 * N := by
  have hmodel := Arc.model_close N q a (Q_pos hq) ha _ ht
  rw [add_sub_cancel] at hmodel
  have hmp : ‖sharpSum N (model q) t - pole N q (t - (a:ℝ)/q)‖ ≤ 8 * (q:ℝ) := hmodel
  have hp := pole_le_tails_int N hq ha t
  refine max_le ?_ (by positivity)
  have h3 := sum_three (LinnikK3Outside.SteppedVariance.E N q t) (sharpSum N (model q) t - pole N q (t - (a:ℝ)/q))
    (pole N q (t - (a:ℝ)/q))
  rw [add_assoc, sub_add_cancel, ← decomp] at h3
  have h4 := pow_le_pow_left₀ (norm_nonneg _) hmp 2
  nlinarith only [h3, h4, hp, hqq]

private theorem gridJ_le (L : ℕ) : (gridJ L:ℝ) ≤ gridRoot L := by
  linarith [gridJ_bound L, Nat.cast_nonneg (α := ℝ) (gridJ L)]

private theorem gridJ_le_cells {L : ℕ} (hl : 10 ≤ L) : (gridJ L:ℝ) ≤ cells L := by
  have hj : (1:ℝ) ≤ gridJ L := by exact_mod_cast (gridJ_lower hl).1
  have hr : 1 ≤ gridRoot L := hj.trans (gridJ_le L)
  refine (gridJ_le L).trans (le_trans (by nlinarith : gridRoot L ≤ gridRoot L ^ 2) ?_)
  rw [gridRoot_sq, cells_cast]
  apply le_mul_of_one_le_left (by positivity)
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  nlinarith

private theorem root_bound {N L : ℕ} (hn : 1 ≤ N)
    (h : (2:ℝ)^L ≤ (N:ℝ)^(0.2805:ℝ)) :
    gridRoot L ^ 2 ≤ (N:ℝ) ∧ gridRoot L ≤ (N:ℝ)^(49995/100000:ℝ) := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  constructor
  · rw [gridRoot_sq]
    exact h.trans ((Real.rpow_le_rpow_of_exponent_le hn'
      (by norm_num : (0.2805:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  · refine (Real.sqrt_le_sqrt h).trans ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)

/-- The stepped bound only uses the upper endpoint for the cell length.
The lower endpoint will first be used when summing over hot cells. -/
theorem cell_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ L : ℕ,
      (2:ℝ)^L ≤ (N:ℝ)^(0.2805:ℝ) → 10 ≤ L →
      ∀ j : ℕ, cell L j ⊆ Set.Ioc (0:ℝ) 1 →
        (∫ t in cell L j, excess N t) ≤ C * (N:ℝ) * logScale N ^ 5 / gridJ L := by
  obtain ⟨C,hC,hvar⟩ := step_bound
  refine ⟨4*C+256, by positivity, ?_⟩
  filter_upwards [Q_interval, eventually_ge_atTop (1:ℕ)] with N hQ hn
  intro L h hl j hj
  obtain ⟨q,a,hq0,hq,ha,ht⟩ := grid_rat hl j
  obtain ⟨hsq,hroot⟩ := root_bound hn h
  have hqQ : q ∈ Q N := hQ (mem_Icc.mpr ⟨hq0, Nat.le_floor (hq.trans hroot)⟩)
  have hjp := (gridJ_lower hl).1
  have hjr : (0:ℝ) < gridJ L := by exact_mod_cast hjp
  have hmul : q * gridJ L ≤ N := by
    have hm := mul_le_mul hq (gridJ_le L) (Nat.cast_nonneg _) (gridRoot_pos L).le
    rw [← sq] at hm
    exact_mod_cast hm.trans hsq
  have hqq := (pow_le_pow_left₀ (Nat.cast_nonneg _) hq 2).trans hsq
  have hv := hvar N q (gridJ L) hq0 hjp hmul (cell L j) measurableSet_Ioc
    hj fun t htc => (ht t htc).2
  have he : Continuous (LinnikK3Outside.SteppedVariance.E N q) := continuous_sharpSum _ _
  have hi : IntegrableOn (fun t => 4 * ‖LinnikK3Outside.SteppedVariance.E N q t‖^2) (cell L j) :=
    (continuous_const.mul (he.norm.pow 2)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hc : IntegrableOn (fun _ : ℝ => 256 * (N:ℝ)) (cell L j) :=
    continuous_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hb : 256 * (N:ℝ) * (1 / cells L) ≤ 256 * N * logScale N ^ 5 / gridJ L := by
    rw [mul_one_div]
    refine (div_le_div_of_nonneg_left (by positivity) hjr (gridJ_le_cells hl)).trans ?_
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (one_le_logScale hn))) hjr.le
  calc
    _ ≤ ∫ t in cell L j, (4 * ‖LinnikK3Outside.SteppedVariance.E N q t‖^2 + 256 * N) := by
      refine setIntegral_mono_on ((excess_continuous N).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self) (hi.add hc) measurableSet_Ioc ?_
      exact fun t htc => excess_point hqQ hqq ha (ht t htc).1
    _ = 4 * (∫ t in cell L j, ‖LinnikK3Outside.SteppedVariance.E N q t‖^2) + 256 * (N:ℝ) * (1 / cells L) := by
      rw [integral_add hi hc, integral_const_mul, setIntegral_const, Measure.real, cell_volume,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm (1 / _)]
    _ ≤ 4 * (C * (N:ℝ) * logScale N ^ 5 / gridJ L) + 256 * N * logScale N ^ 5 / gridJ L := by
      exact add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num)) hb
    _ = _ := by ring

end
end GBLin.Pressure.Minor

end

/- FiberMinorRate -/
section

/-!
Pass from the lower growth condition on L to exponential decay.
The grid identity and limiting argument follow LongBad of this development,
with exponent 3467/10000 for the conditional spectrum.
-/
namespace GBLin.Pressure.Minor
open Filter LongArc LinnikK3Outside.SteppedVariance
open scoped Topology

private theorem log_le_quad {N L : ℕ} (hl : 1 ≤ L)
    (h : (Real.log N)^3 ≤ 8 * (L:ℝ)^4) : Real.log N ≤ 2 * (L:ℝ)^2 := by
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hl
  apply (pow_le_pow_iff_left₀ (Real.log_natCast_nonneg _) (by positivity)
    (by decide : 3 ≠ 0)).mp
  calc
    _ ≤ 8 * (L:ℝ)^4 := h
    _ ≤ 8 * (L:ℝ)^6 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl' (by decide)) (by norm_num)
    _ = _ := by ring

theorem log_bound {N L : ℕ} (hn : 1 ≤ N) (hl : 1 ≤ L)
    (h : (Real.log N)^3 ≤ 8 * (L:ℝ)^4) : logScale N ≤ 6 * (L:ℝ)^2 := by
  have hs := one_le_pow₀ (by exact_mod_cast hl : (1:ℝ) ≤ L) (n := 2)
  rw [logScale, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  linarith only [hs, log_le_quad hl h, Real.log_two_lt_d9]

theorem seq_growth {P : ℕ → Prop} (hP : ∀ᶠ L : ℕ in atTop, P L) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, 1 ≤ L → (Real.log N)^3 ≤ 8 * (L:ℝ)^4 → P L := by
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hP
  have hlim : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop (2 * (L₀:ℝ)^2)] with N hv L hl h
  apply hL₀
  apply (Nat.cast_le (α := ℝ)).mp
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  linarith only [log_le_quad hl h, hv]

private theorem grid_exp (L : ℕ) :
    Real.exp (-(3467 / 10000) * L) * (2:ℝ)^L =
      Real.exp (-(3467 / 10000 - Real.log 2 / 2) * L) * gridRoot L := by
  have he : gridRoot L = Real.exp ((L:ℝ) * Real.log 2 / 2) := by
    rw [← Real.log_pow, ← Real.log_sqrt (by positivity), Real.exp_log (by positivity)]
    rfl
  rw [he, ← Real.exp_log (by positivity : (0:ℝ) < 2 ^ L), Real.log_pow,
      ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem grid_saving (A C ε : ℝ) (hA : 0 < A) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop,
      (A * cells L * Real.exp (-(3467 / 10000) * L)) * C * (6 * (L:ℝ)^2)^5 ≤
        ε * gridJ L := by
  let δ : ℝ := 3467 / 10000 - Real.log 2 / 2
  let K : ℝ := 64000 * A * C * 6^5
  have hδ : 0 < δ := by unfold δ; linarith [Real.log_two_lt_d9]
  have hK : 0 < K := by unfold K; positivity
  have hlim : Tendsto (fun L : ℕ => (L:ℝ)^12 * Real.exp (-δ * L)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((12:ℕ):ℝ) δ hδ).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < ε / K by positivity)),
    eventually_ge_atTop (10:ℕ)] with L h hl
  have hs := (lt_div_iff₀ hK).mp h
  calc
    _ = A * C * 1000 * 6^5 * (L:ℝ)^12 * (Real.exp (-(3467 / 10000) * L) * 2^L) := by
      rw [cells_cast]
      ring
    _ = A * C * 1000 * 6^5 * (L:ℝ)^12 * (Real.exp (-δ * L) * gridRoot L) := by
      rw [grid_exp]
    _ ≤ A * C * 1000 * 6^5 * (L:ℝ)^12 * (Real.exp (-δ * L) * (64 * gridJ L)) := by
      gcongr
      exact (gridJ_lower hl).2
    _ = ((L:ℝ)^12 * Real.exp (-δ * L) * K) * gridJ L := by unfold K; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs.le (by positivity)

end GBLin.Pressure.Minor

end

/- FiberMinorEnergy -/
section

/-!
Transfer the von Mangoldt excess estimate to the full prime sum. The two
contributions from replacing the coefficients are charged on the entire circle,
and the principal-part tails just once on the complement of the major arcs.
-/

namespace GBLin.Pressure.Minor

open Filter MeasureTheory LongArc LinnikK3Outside.SteppedVariance
open scoped Topology

private theorem split_energy {A : Set ℝ} (hA : A ⊆ Set.Ioc (0:ℝ) 1)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    (∫ t in A, ‖f t‖^2) ≤ 2 * (∫ t in Set.Ioc (0:ℝ) 1, ‖f t - g t‖^2) +
      2 * ∫ t in A, ‖g t‖^2 := by
  have hi : IntegrableOn (fun t => ‖f t - g t‖^2) (Set.Ioc (0:ℝ) 1) :=
    ((hf.sub hg).norm.pow 2).integrableOn_Ioc
  have hj : IntegrableOn (fun t => ‖g t‖^2) A := (hg.norm.pow 2).integrableOn_Ioc.mono_set hA
  calc
    _ ≤ ∫ t in A, (2 * ‖f t - g t‖^2 + 2 * ‖g t‖^2) := by
      refine integral_mono ((hf.norm.pow 2).integrableOn_Ioc.mono_set hA)
        (((hi.mono_set hA).const_mul _).add (hj.const_mul _)) ?_
      intro t
      have ht := GoldbachLinnikTriple.norm_sq_add_le_weighted 1 zero_lt_one (f t - g t) (g t)
      rw [sub_add_cancel] at ht
      norm_num at ht
      exact ht
    _ ≤ _ := by
      rw [integral_add ((hi.mono_set hA).const_mul _) (hj.const_mul _),
        integral_const_mul, integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (setIntegral_mono_set hi
        (ae_of_all _ (fun _ => sq_nonneg _)) (ae_of_all _ hA)) (by norm_num)) le_rfl

private theorem mangoldt_energy {N : ℕ} {A : Set ℝ}
    (hA : A ⊆ Set.Ioc (0:ℝ) 1 ∩ (maj N)ᶜ) :
    (∫ t in A, ‖SΛ N t‖^2) ≤ (∫ t in A, excess N t) +
      4 * ∫ t in Set.Ioc (0:ℝ) 1 ∩ (maj N)ᶜ, tails N t := by
  have hA' := hA.trans Set.inter_subset_left
  have hi : IntegrableOn (excess N) A := (excess_continuous N).integrableOn_Ioc.mono_set hA'
  have ht : IntegrableOn (tails N) (Set.Ioc (0:ℝ) 1 ∩ (maj N)ᶜ) :=
    (tails_continuous N).integrableOn_Ioc.mono_set Set.inter_subset_left
  have hc : Continuous (SΛ N) := continuous_sharpSum _ _
  calc
    _ ≤ ∫ t in A, (excess N t + 4 * tails N t) := by
      refine integral_mono ((hc.norm.pow 2).integrableOn_Ioc.mono_set hA')
        (hi.add ((ht.mono_set hA).const_mul _)) ?_
      intro t
      exact sub_le_iff_le_add.mp (le_max_left _ _)
    _ ≤ _ := by
      rw [integral_add hi ((ht.mono_set hA).const_mul _), integral_const_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (setIntegral_mono_set ht
        (ae_of_all _ (tails_nonneg N)) (ae_of_all _ hA)) (by norm_num))

theorem energy_of_excess (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Set ℝ, A ⊆ Set.Ioc (0:ℝ) 1 ∩ (maj N)ᶜ →
      (∫ t in A, excess N t) ≤ ε / 32 * N → (∫ t in A, ‖Sp N t‖^2) ≤ ε * N := by
  have hp : 0 < ε / 32 := by positivity
  have hlim : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [clip_energy _ hp, cut_energy _ hp, tails_bound _ hp,
    hlim.eventually_ge_atTop 1] with N hclip hcut htail hlog A hA he
  have hA' := hA.trans Set.inter_subset_left
  have hd := div_le_self (show 0 ≤ ε / 32 * N by positivity) (one_le_pow₀ hlog (n:=4))
  have hc : Continuous (SΛ N) := continuous_sharpSum _ _
  have h1 := split_energy hA' (Sp_continuous N) (S_continuous N)
  have h2 := split_energy hA' (S_continuous N) hc
  have h3 := mangoldt_energy hA
  have h4 : (∫ t in Set.Ioc (0:ℝ) 1, ‖S N t - SΛ N t‖^2) ≤ ε / 32 * N := hcut.trans hd
  linarith only [hclip.trans hd, h4, htail, h1, h2, h3, he, mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) N)]

end GBLin.Pressure.Minor

end

/- FiberMinor -/
section

/-!
The high spectrum for any fixed number of exponent classes has negligible
continuous prime energy away from the full major arcs. This uses the same
cell summation as LongBad, with hot cells supplied by the pressure net.
-/
namespace GBLin.Pressure

open Finset Filter MeasureTheory LongArc LinnikK3Outside.SteppedVariance

theorem hot_excess (d : ℕ) [NeZero d] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) [NeZero m],
      (Real.log N)^3 ≤ 8 * ((d*m:ℕ):ℝ)^4 →
      (2:ℝ)^(d*m) ≤ (N:ℝ)^(0.2805:ℝ) →
      (∫ t in hotSet d m, excess N t) ≤ ε * N := by
  obtain ⟨A,hA,hcard⟩ := hot_bound d
  obtain ⟨C,hC,hvar⟩ := Minor.cell_energy
  filter_upwards [hvar, Minor.seq_growth (Minor.grid_saving A C ε hA hC hε),
    Minor.seq_growth (eventually_ge_atTop (20:ℕ)), eventually_ge_atTop (1:ℕ)]
    with N hv hsave hL hn
  intro m _ hlog hu
  have h1 : 1 ≤ d*m := Nat.mul_pos (NeZero.pos d) (NeZero.pos m)
  have hl := hL (d*m) h1 hlog
  have h10 : 10 ≤ d*m := by omega
  have hj : (0:ℝ) < gridJ (d*m) := by exact_mod_cast (gridJ_lower h10).1
  have hs : ((hot d m).card : ℝ) * C * (6 * ((d*m:ℕ):ℝ)^2)^5 ≤ ε * gridJ (d*m) :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hcard m hl) hC.le) (by positivity)).trans
      (hsave (d*m) h1 hlog)
  have hlog' : 0 < logScale N := zero_lt_one.trans_le (one_le_logScale hn)
  rw [hotSet, integral_biUnion_finset (s := cell (d*m)) (hot d m)
    (fun _ _ => measurableSet_Ioc) (hot_disjoint d m)
    (fun _ _ => (excess_continuous N).integrableOn_Ioc)]
  calc
    _ ≤ ∑ _j ∈ hot d m, C * (N:ℝ) * (6 * ((d*m:ℕ):ℝ)^2)^5 / gridJ (d*m) := by
      refine sum_le_sum fun j hj' => ?_
      have hsub : cell (d*m) j ⊆ Set.Ioc (0:ℝ) 1 :=
        fun _ ht => hot_inside (d := d) (m := m) (Set.mem_biUnion hj' ht)
      refine (hv (d*m) hu h10 j hsub).trans ?_
      gcongr
      exact Minor.log_bound hn h1 hlog
    _ = (((hot d m).card:ℝ) * C * (6 * ((d*m:ℕ):ℝ)^2)^5) * N / gridJ (d*m) := by
      rw [sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      rw [div_le_iff₀ hj, mul_right_comm ε]
      exact mul_le_mul_of_nonneg_right hs (by positivity)

theorem fiber_minor_hot (d : ℕ) [NeZero d] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) [NeZero m],
      (Real.log N)^3 ≤ 8 * ((d*m:ℕ):ℝ)^4 →
      (2:ℝ)^(d*m) ≤ (N:ℝ)^(0.2805:ℝ) →
      (∫ t in hotSet d m \ maj N, ‖Sp N t‖^2) ≤ ε * N := by
  filter_upwards [Minor.energy_of_excess ε hε, hot_excess d (ε/32) (by positivity)]
    with N he hx
  intro m _ hlog hu
  refine he _ (fun _ ht => ⟨hot_inside ht.1, ht.2⟩) ?_
  exact (setIntegral_mono_set ((excess_continuous N).integrableOn_Ioc.mono_set hot_inside)
    (ae_of_all _ (excess_nonneg N)) (ae_of_all _ Set.sdiff_subset)).trans (hx m hlog hu)

theorem fiber_minor (d : ℕ) [NeZero d] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) [NeZero m],
      (Real.log N)^3 ≤ 8 * ((d*m:ℕ):ℝ)^4 →
      (2:ℝ)^(d*m) ≤ (N:ℝ)^(0.2805:ℝ) →
      (∫ t in (Set.Ioc (0:ℝ) 1 ∩ {t | (52205:ℝ)/100000 < xx d m t}) \ maj N, ‖Sp N t‖^2)
        ≤ ε * N := by
  filter_upwards [fiber_minor_hot d ε hε] with N h
  intro m _ hlog hu
  have hi : IntegrableOn (fun t => ‖Sp N t‖^2) (hotSet d m \ maj N) :=
    ((Sp_continuous N).norm.pow 2).integrableOn_Ioc.mono_set (Set.sdiff_subset.trans hot_inside)
  have hs : (Set.Ioc (0:ℝ) 1 ∩ {t | (52205:ℝ)/100000 < xx d m t}) \ maj N ⊆
      hotSet d m \ maj N := fun _ ht => ⟨hot_cover d m ht.1, ht.2⟩
  exact (setIntegral_mono_set hi (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ hs)).trans (h m hlog hu)

end GBLin.Pressure

end

/- FiberFourierDefs -/
section

/-! Finite Fourier coefficients for the translates on one residue class. -/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

namespace GBLin.Fiber

def phase {T : ℕ} [NeZero T] (t i : ZMod T) : ℂ :=
  ph (t.val * (i.val / (T : ℝ)))

def coef {T : ℕ} [NeZero T] (f : ZMod T → ℂ) (i : ZMod T) : ℂ :=
  𝔼 t, f t * conj (phase t i)

def shifts (T M d m : ℕ) [NeZero T] (a : Fin d) (i : Fin m) : ZMod T :=
  tupleH M d a i

end GBLin.Fiber

end

end

/- FiberFourier -/
section

/-! Orthogonality, inversion and Plancherel for a finite cyclic fiber.
On the conditional shifts, a common unit phase for each label relates
the multiplier to the binary exponential sums. -/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

namespace GBLin.Fiber

variable {T : ℕ} [NeZero T]

private theorem std_nat (n : ℕ) (i : ZMod T) :
    ZMod.stdAddChar ((n : ZMod T) * i) = ph (n * (i.val / (T : ℝ))) := by
  have he : (((n * i.val : ℕ) : ℤ) : ZMod T) = (n : ZMod T) * i := by simp
  rw [← he, ZMod.stdAddChar_coe, ph]
  congr 1
  push_cast
  ring

theorem phase_char (t i : ZMod T) : phase t i = ZMod.stdAddChar (t*i) := by
  simpa only [ZMod.natCast_zmod_val, phase] using (std_nat t.val i).symm

theorem phase_natCast (n : ℕ) (i : ZMod T) :
    phase n i = ph (n * (i.val / (T : ℝ))) := by
  rw [phase_char, std_nat]

theorem phase_comm (t i : ZMod T) : phase t i = phase i t := by
  rw [phase_char, phase_char, mul_comm]

theorem phase_waves : CP.Waves (@phase T _) where
  unit t i := Complex.norm_exp_ofReal_mul_I _
  add t u i := by rw [phase_char, add_mul, AddChar.map_add_eq_mul, phase_char, phase_char]
  sub t u i := by
    rw [phase_char, sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj,
      phase_char, phase_char]

theorem phase_orth : CP.OrthSys (@phase T _) (T : ℝ) := by
  intro i j
  simp_rw [phase_char, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg, ← mul_sub]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar T), ZMod.card]
  simp [sub_eq_zero]

theorem synth_coef (f : ZMod T → ℂ) : CP.synth phase (coef f) = f := by
  funext t
  unfold CP.synth coef
  simp only [Fintype.expect_eq_sum_div_card, ZMod.card, div_mul_eq_mul_div, sum_mul,
    ← sum_div]
  rw [sum_comm]
  have ht : (T : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne T
  have row (u : ZMod T) : (∑ i, f u * conj (phase u i) * phase t i) =
      f u * (if t = u then ((T : ℝ) : ℂ) else 0) := by
    have ho : (∑ i, phase i t * conj (phase i u)) =
        if t = u then ((T : ℝ) : ℂ) else 0 := by
      by_cases htu : t = u <;> simpa [htu] using phase_orth t u
    rw [← ho]
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [phase_comm u i, phase_comm t i]
    ring
  simp only [row, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, Complex.ofReal_natCast,
    mul_div_cancel_right₀ _ ht]

theorem parseval (f : ZMod T → ℂ) : (𝔼 t, ‖f t‖^2) = ∑ i, ‖coef f i‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_expect, Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj']
  calc
    _ = 𝔼 t, f t * conj (CP.synth phase (coef f) t) := by rw [synth_coef]
    _ = _ := by
      simp only [CP.synth, map_sum, mul_sum, expect_sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [show coef f i = 𝔼 t, f t * conj (phase t i) from rfl, expect_mul]
      refine expect_congr rfl fun t _ => ?_
      rw [map_mul]
      ring

private theorem shifts_phase {M d m : ℕ} (hM : 0 < M)
    (a : Fin d) (i : Fin m) (hd : M ∣ 2^(a.val+1) * (2^(d*i.val)-1))
    (j : ZMod T) :
    phase (shifts T M d m a i) j *
      ph (((2^(a.val+1):ℕ):ℝ) * ((j.val:ℝ) / ((M*T:ℕ):ℝ))) =
      ph (((2^(a.val+1+d*i.val):ℕ):ℝ) * ((j.val:ℝ) / ((M*T:ℕ):ℝ))) := by
  have he : tupleH M d a i * M + 2^(a.val+1) = 2^(a.val+1+d*i.val) := by
    rw [tupleH, Nat.div_mul_cancel hd, pow_add 2 (a.val+1), ← Nat.mul_succ,
      Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide : 0 < 2))]
  have ht : (T : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne T
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [shifts, phase_natCast, ← ph_add, ← he]
  congr 1
  push_cast
  field_simp

theorem density_eq {M d m : ℕ} [NeZero d] [NeZero m] (hM : 0 < M)
    (hd : ∀ (a : Fin d) (i : Fin m), M ∣ 2^(a.val+1) * (2^(d*i.val)-1))
    (j : ZMod T) :
    CP.density phase (shifts T M d m) j = Pressure.xx d m ((j.val:ℝ) / ((M*T:ℕ):ℝ)) := by
  refine expect_congr rfl fun a _ => ?_
  let t : ℝ := (j.val:ℝ) / ((M*T:ℕ):ℝ)
  let u := ph (((2^(a.val+1):ℕ):ℝ) * t)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have he : CP.sym phase (shifts T M d m) j a * u = Pressure.zz d m a t := by
    rw [CP.sym, expect_mul]
    exact expect_congr rfl fun i _ => shifts_phase hM a i (hd a i) j
  change ‖CP.sym phase (shifts T M d m) j a‖^2 = ‖Pressure.zz d m a t‖^2
  rw [← he, norm_mul, hu, mul_one]

end GBLin.Fiber

end

end

/- FiberSampleDefs -/
section

/-! A trigonometric polynomial on the original arithmetic progression. -/
noncomputable section
open Finset

namespace GBLin.Fiber

def polySum {T : ℕ} [NeZero T] (M r : ℕ) (f : ZMod T → ℂ) (t : ℝ) : ℂ :=
  ∑ k : ZMod T, f k * ph (-(((r+M*k.val:ℕ):ℝ)*t))

end GBLin.Fiber

end

end

/- FiberSampleBand -/
section

/-! Finite sums of waves supported on the multiples of M between -D and D.
The integral of one wave uses the computation from ContinuousParseval.lean
and PressureTransfer.lean. -/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

namespace GBLin.Fiber

inductive Band (M D : ℕ) : (ℝ → ℂ) → Prop
  | atom (n : ℤ) (hm : (M:ℤ) ∣ n) (hd : n.natAbs ≤ D) :
      Band M D (fun t => ph ((n:ℝ) * t))
  | plus {f g : ℝ → ℂ} (hf : Band M D f) (hg : Band M D g) :
      Band M D (fun t => f t + g t)
  | scale (z : ℂ) {f : ℝ → ℂ} (hf : Band M D f) :
      Band M D (fun t => z * f t)

namespace Band

variable {M D E : ℕ} {f g : ℝ → ℂ}

theorem const (z : ℂ) : Band M D (fun _ => z) := by
  simpa [ph] using (Band.atom (M := M) (D := D) 0 (dvd_zero _) (by simp)).scale z

theorem mono (hf : Band M D f) (hle : D ≤ E) : Band M E f := by
  induction hf with
  | atom n hm hd => exact atom n hm (hd.trans hle)
  | plus _ _ ih ig => exact ih.plus ig
  | scale z _ ih => exact ih.scale z

theorem times (hf : Band M D f) (hg : Band M E g) : Band M (D+E) (fun t => f t * g t) := by
  induction hf with
  | atom n hm hd =>
    induction hg with
    | atom k hk he =>
      have h := atom (n+k) (dvd_add hm hk) ((Int.natAbs_add_le n k).trans (Nat.add_le_add hd he))
      simpa only [Int.cast_add, add_mul, ph_add] using h
    | plus _ _ ih ig => simp only [mul_add]; exact ih.plus ig
    | scale z _ ih => simp only [mul_left_comm _ z]; exact ih.scale z
  | plus _ _ ih ig => simp only [add_mul]; exact ih.plus ig
  | scale z _ ih => simp only [mul_assoc]; exact ih.scale z

theorem power (hf : Band M D f) (n : ℕ) : Band M (D*n) (fun t => f t ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const 1
  | succ n ih =>
    simp only [Nat.mul_succ, pow_succ]
    exact ih.times hf

theorem sum {ι : Type} (S : Finset ι) (u : ι → ℝ → ℂ)
    (hu : ∀ i ∈ S, Band M D (u i)) : Band M D (fun t => ∑ i ∈ S, u i t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const 0
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (hu i (mem_insert_self _ _)).plus (ih fun j hj => hu j (mem_insert_of_mem hj))

theorem avg {ι : Type} [Fintype ι] (u : ι → ℝ → ℂ)
    (hu : ∀ i, Band M D (u i)) : Band M D (fun t => 𝔼 i, u i t) := by
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  exact (sum univ u fun i _ => hu i).scale _

theorem continuous (hf : Band M D f) : Continuous f := by
  induction hf with
  | atom => unfold ph; fun_prop
  | plus _ _ ih ig => exact ih.add ig
  | scale _ _ ih => exact continuous_const.mul ih

private theorem integral_ph (n : ℤ) :
    (∫ t in (0:ℝ)..1, ph ((n:ℝ) * t)) = if n = 0 then 1 else 0 := by
  let z : ℂ := (n:ℂ) * (2 * Real.pi * Complex.I)
  have e (t : ℝ) : ph ((n:ℝ) * t) = Complex.exp (z * t) := by
    unfold ph z
    congr 1
    push_cast
    ring
  simp_rw [e]
  by_cases hn : n = 0
  · simp [hn, z]
  · have hz : z ≠ 0 := by
      unfold z
      exact mul_ne_zero (by exact_mod_cast hn)
        (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    rw [integral_exp_mul_complex hz]
    simp [z, Complex.exp_int_mul_two_pi_mul_I, hn]

private theorem grid_avg {T : ℕ} [NeZero T] (hM : 0 < M)
    (n : ℤ) (hm : (M:ℤ) ∣ n) (hd : n.natAbs < M*T) :
    (𝔼 j : ZMod T, ph ((n:ℝ) * (j.val / ((M*T:ℕ):ℝ)))) = if n = 0 then 1 else 0 := by
  obtain ⟨k, rfl⟩ := hm
  have hM' : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have he (j : ZMod T) :
      ph ((((M:ℤ)*k:ℤ):ℝ) * (j.val / ((M*T:ℕ):ℝ))) =
        ZMod.stdAddChar (j * (k:ZMod T)) := by
    have hj : ((j.val:ℤ) : ZMod T) = j := by simp
    rw [← show (((j.val:ℤ)*k:ℤ) : ZMod T) = j * (k:ZMod T) by rw [Int.cast_mul, hj],
      ZMod.stdAddChar_coe, ph]
    congr 1
    push_cast
    field_simp
  rw [Fintype.expect_eq_sum_div_card]
  simp_rw [he]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar T), ZMod.card]
  have hk : k.natAbs < (T:ℤ).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hd
    simpa only [Int.natAbs_natCast] using (Nat.lt_of_mul_lt_mul_left hd)
  have hiff : (k:ZMod T) = 0 ↔ (M:ℤ)*k = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, mul_eq_zero]
    have hm' : (M:ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    exact ⟨fun h => Or.inr (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h hk),
      fun h => (h.resolve_left hm').symm ▸ dvd_zero _⟩
  have ht : (T:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne T
  rw [if_congr hiff rfl rfl]
  split <;> simp [ht]

theorem grid {T : ℕ} [NeZero T] (hf : Band M D f) (hM : 0 < M) (hd : D < M*T) :
    (∫ t in (0:ℝ)..1, f t) = 𝔼 j : ZMod T, f (j.val / ((M*T:ℕ):ℝ)) := by
  induction hf with
  | atom n hm hn => rw [integral_ph, grid_avg hM n hm (hn.trans_lt hd)]
  | plus hf hg ih ig =>
    rw [intervalIntegral.integral_add (hf.continuous.intervalIntegrable _ _)
      (hg.continuous.intervalIntegrable _ _), ih, ig, expect_add_distrib]
  | scale z _ ih => rw [intervalIntegral.integral_const_mul, ih, mul_expect]

end Band
end GBLin.Fiber

end

end

/- FiberSampleSupport -/
section

/-! Frequency bounds for both factors in the sampling identity. -/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

namespace GBLin.Fiber

theorem ph_conj (x : ℝ) : conj (ph x) = ph (-x) := by
  unfold ph
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

namespace Band

variable {M D : ℕ}

theorem norm_sq_sum {ι : Type} [Fintype ι] (f : ι → ℂ) (u : ι → ℤ)
    (hm : ∀ i j, (M:ℤ) ∣ u i - u j)
    (hd : ∀ i j, f i ≠ 0 → f j ≠ 0 → (u i - u j).natAbs ≤ D) :
    Band M D (fun t => ((‖∑ i, f i * ph ((u i:ℝ)*t)‖^2 : ℝ):ℂ)) := by
  simp only [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum, map_mul, ph_conj]
  refine Band.sum univ (fun i t => ∑ j, f i * ph ((u i:ℝ)*t) *
    (conj (f j) * ph (-((u j:ℝ)*t)))) fun i _ => ?_
  refine Band.sum univ (fun j t => f i * ph ((u i:ℝ)*t) *
    (conj (f j) * ph (-((u j:ℝ)*t)))) fun j _ => ?_
  by_cases hi : f i = 0
  · simp only [hi, zero_mul]
    exact const 0
  by_cases hj : f j = 0
  · simp only [hj, map_zero, zero_mul, mul_zero]
    exact const 0
  have he (t : ℝ) : f i * ph ((u i:ℝ)*t) * (conj (f j) * ph (-((u j:ℝ)*t))) =
      f i * conj (f j) * ph (((u i - u j : ℤ):ℝ) * t) := by
    rw [Int.cast_sub, sub_mul, sub_eq_add_neg, ph_add]
    ring
  simp_rw [he]
  exact (atom (u i-u j) (hm i j) (hd i j hi hj)).scale _

theorem pressure {d m : ℕ} [NeZero d] [NeZero m]
    (hd : ∀ (a : Fin d) (i : Fin m), M ∣ 2^(a.val+1) * (2^(d*i.val)-1)) :
    Band M (2^(d*m)) (fun t => (Pressure.xx d m t:ℂ)) := by
  simp only [Pressure.xx, Complex.ofReal_expect]
  refine Band.avg (fun a t => ((‖Pressure.zz d m a t‖^2 : ℝ):ℂ)) fun a => ?_
  let u : Fin m → ℕ := fun i => 2^(a.val+1+d*i.val)
  have he (i : Fin m) : (M:ℤ) ∣ (u i:ℤ) - (2:ℤ)^(a.val+1) := by
    have hp : 1 ≤ (2:ℕ)^(d*i.val) := Nat.one_le_pow _ _ (by decide)
    have hcast : (M:ℤ) ∣ ((2^(a.val+1)*(2^(d*i.val)-1):ℕ):ℤ) := by
      exact_mod_cast hd a i
    rw [Nat.cast_mul, Nat.cast_sub hp, Nat.cast_one, Nat.cast_pow, Nat.cast_pow,
      mul_sub, mul_one, ← pow_add] at hcast
    simpa only [u, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hu (i : Fin m) : u i ≤ 2^(d*m) := by
    have hl := Nat.mul_le_mul_left d (Nat.succ_le_of_lt i.isLt)
    rw [Nat.mul_succ] at hl
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hzz (t : ℝ) :
      Pressure.zz d m a t = ∑ i : Fin m, (m:ℂ)⁻¹ * ph ((((u i:ℕ):ℤ):ℝ)*t) := by
    rw [Pressure.zz, Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_eq_inv_mul, mul_sum]
    simp only [u, Int.cast_natCast]
  simp_rw [hzz]
  refine norm_sq_sum (fun _ => (m:ℂ)⁻¹) (fun i => (u i : ℤ)) ?_ ?_
  · intro i j
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (he i) (he j)
  · intro i j _ _
    have := hu i
    have := hu j
    omega

theorem polynomial {g : ℝ → ℝ} (hg : Band M D (fun t => (g t:ℂ))) (p : Polynomial ℝ) :
    Band M (D*p.natDegree) (fun t => ((p.eval (g t) : ℝ) : ℂ)) := by
  simp only [Polynomial.eval_eq_sum_range, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  refine Band.sum (range (p.natDegree+1)) (fun i t => (p.coeff i:ℂ) * (g t:ℂ)^i) fun i hi => ?_
  exact ((hg.power i).mono (Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp (mem_range.mp hi)))).scale _

theorem sum_progression {T : ℕ} [NeZero T] {r : ℕ} (f : ZMod T → ℂ)
    (hf : ∀ k, f k ≠ 0 → r + M*k.val ≤ D) :
    Band M D (fun t => ((‖polySum M r f t‖^2 : ℝ):ℂ)) := by
  let u : ZMod T → ℤ := fun k => -((r+M*k.val:ℕ):ℤ)
  have hu (k j : ZMod T) : (M:ℤ) ∣ u k - u j := by
    refine ⟨(j.val:ℤ)-k.val, ?_⟩
    unfold u
    push_cast
    ring
  have hl (k j : ZMod T) (hk : f k ≠ 0) (hj : f j ≠ 0) : (u k - u j).natAbs ≤ D := by
    have := hf k hk
    have := hf j hj
    unfold u
    omega
  simpa only [u, polySum, Int.cast_neg, Int.cast_natCast, neg_mul] using norm_sq_sum f u hu hl

end Band

end GBLin.Fiber

end

end

/- FiberSample -/
section

/-! Discrete sampling of a pressure polynomial against a progression.
All frequencies in the product are multiples of M. Strict support prevents
a nonzero multiple of MT from contributing to the T-point average. -/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

namespace GBLin.Fiber

variable {T M d m r : ℕ} [NeZero T]

theorem polySum_grid (hM : 0 < M) (r : ℕ) (f : ZMod T → ℂ) (j : ZMod T) :
    ‖polySum M r f (j.val / ((M*T:ℕ):ℝ))‖^2 = (T:ℝ)^2 * ‖coef f j‖^2 := by
  let u := ph (-(r * (j.val / ((M*T:ℕ):ℝ))))
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have he (k : ZMod T) :
      ph (-(((r+M*k.val:ℕ):ℝ) * (j.val / ((M*T:ℕ):ℝ)))) = u * conj (phase k j) := by
    rw [phase, ph_conj]
    unfold u
    rw [← ph_add]
    congr 1
    have hm : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    push_cast
    field_simp
    ring
  have hc : (T:ℂ) * coef f j = ∑ k, f k * conj (phase k j) := by
    rw [coef, ← Fintype.card_mul_expect, ZMod.card]
  have h : polySum M r f (j.val / ((M*T:ℕ):ℝ)) = u * ((T:ℂ) * coef f j) := by
    rw [polySum, hc, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [he, mul_left_comm]
  rw [h, norm_mul, hu, one_mul, norm_mul, Complex.norm_natCast, mul_pow]

variable [NeZero d] [NeZero m]

private theorem grid_real {D : ℕ} {F : ℝ → ℝ}
    (hf : Band M D (fun t => (F t : ℂ))) (hM : 0 < M) (hD : D < M*T) :
    (∫ t in (0:ℝ)..1, F t) = 𝔼 j : ZMod T, F (j.val / ((M*T:ℕ):ℝ)) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_expect]
  exact hf.grid hM hD

theorem sample_eq (hM : 0 < M)
    (hd : ∀ (a : Fin d) (i : Fin m), M ∣ 2^(a.val+1)*(2^(d*i.val)-1))
    (hr : r < M) (f : ZMod T → ℂ) (p : Polynomial ℝ)
    (hf : ∀ k : ZMod T, f k ≠ 0 → r+M*k.val < M*T - 2^(d*m)*p.natDegree) :
    (1/(T:ℝ)) * (∫ t in (0:ℝ)..1, p.eval (Pressure.xx d m t) * ‖polySum M r f t‖^2) =
      ∑ j : ZMod T, p.eval (CP.density phase (shifts T M d m) j) * ‖coef f j‖^2 := by
  let D := 2^(d*m)*p.natDegree
  by_cases hD : D < M*T
  · let B := M*T - D - 1
    have hb : ∀ k, f k ≠ 0 → r + M*k.val ≤ B := by
      intro k hk
      have h : r + M*k.val < M*T - D := hf k hk
      unfold B
      omega
    have hs : Band M (D+B) (fun t =>
        ((p.eval (Pressure.xx d m t) * ‖polySum M r f t‖^2 : ℝ):ℂ)) := by
      simp only [Complex.ofReal_mul]
      exact ((Band.pressure hd).polynomial p).times (Band.sum_progression f hb)
    have hDB : D+B < M*T := by unfold B; omega
    rw [grid_real hs (Nat.zero_lt_of_lt hr) hDB, Fintype.expect_eq_sum_div_card, ZMod.card,
      sum_div, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [density_eq hM hd, polySum_grid hM]
    have ht : (T:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne T
    field_simp
  · have hz (k : ZMod T) : f k = 0 := by
      by_contra hk
      have h : r+M*k.val < M*T-D := hf k hk
      omega
    simp [polySum, coef, hz]

end GBLin.Fiber

end

end

/- FiberHighTail -/
section

/-! Trim the end of a residue class to make room for the Fourier bandwidth
of a polynomial cutoff. Each deleted point costs at most four log-squares. -/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators ComplexConjugate

namespace GBLin.Fiber

variable {T M d m r D : ℕ} [NeZero T]

theorem polySum_integral [NeZero d] [NeZero m] (hM : 0 < M)
    (hd : ∀ (a : Fin d) (i : Fin m), M ∣ 2^(a.val+1)*(2^(d*i.val)-1))
    (hr : r < M) (f : ZMod T → ℂ) :
    (1/(T:ℝ)) * (∫ t in Set.Ioc (0:ℝ) 1, ‖polySum M r f t‖^2) = 𝔼 k, ‖f k‖^2 := by
  have hs : ∀ k : ZMod T, f k ≠ 0 → r+M*k.val < M*T - 2^(d*m)*(1:Polynomial ℝ).natDegree := by
    intro k _
    have h := Nat.mul_le_mul_left M (Nat.succ_le_of_lt k.val_lt)
    rw [Nat.mul_succ] at h
    simp only [Polynomial.natDegree_one, mul_zero, Nat.sub_zero]
    omega
  simpa only [intervalIntegral.integral_of_le zero_le_one, Polynomial.eval_one, one_mul,
    parseval f] using sample_eq hM hd hr f 1 hs

theorem continuous_polySum (M r : ℕ) (f : ZMod T → ℂ) :
    Continuous (polySum M r f) := by
  unfold polySum ph
  fun_prop

theorem coef_sub (f g : ZMod T → ℂ) (j : ZMod T) :
    coef (f-g) j = coef f j - coef g j := by
  simp only [coef, Pi.sub_apply, sub_mul, expect_sub_distrib]

theorem polySum_sub (M r : ℕ) (f g : ZMod T → ℂ) (t : ℝ) :
    polySum M r (f-g) t = polySum M r f t - polySum M r g t := by
  simp only [polySum, Pi.sub_apply, sub_mul, sum_sub_distrib]

namespace High

def early (M r D : ℕ) (f : ZMod T → ℂ) (k : ZMod T) : ℂ :=
  if r + M*k.val < M*T-D then f k else 0

omit [NeZero T] in
theorem early_support (f : ZMod T → ℂ) (k : ZMod T) (hk : early M r D f k ≠ 0) :
    r + M*k.val < M*T-D := by
  by_contra he
  exact hk (by simp [early, he])

theorem tail_card (hr : r < M) :
    (univ.filter fun k : ZMod T => ¬ r + M*k.val < M*T-D).card ≤ D := by
  refine (card_le_card_of_injOn (t := range D) (fun k : ZMod T => T - k.val - 1)
    ?_ ?_).trans_eq (card_range _)
  · intro k hk
    have hk' := (mem_filter.mp hk).2
    have hlt := k.val_lt
    have hp := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at hp
    have hl := Nat.mul_le_mul_right (T - (k.val+1)) (show 1 ≤ M from by omega)
    rw [one_mul, Nat.mul_sub, Nat.mul_succ] at hl
    apply mem_range.mpr
    change T-k.val-1 < D
    omega
  · intro i _ j _ he
    change T - i.val - 1 = T - j.val - 1 at he
    have hi := i.val_lt
    have hj := j.val_lt
    exact ZMod.val_injective _ (by omega)

theorem tail_mass (hr : r < M) (D : ℕ) (f : ZMod T → ℂ)
    (hf : ∀ k, ‖f k‖ ≤ 2 * Real.log ((M*T:ℕ):ℝ)) :
    (𝔼 k, ‖(f - early M r D f) k‖^2) ≤
      D * (2 * Real.log ((M*T:ℕ):ℝ))^2 / (T:ℝ) := by
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let S := univ.filter (fun k : ZMod T => ¬ r + M*k.val < M*T-D)
  calc
    _ = ∑ k ∈ S, ‖f k‖^2 := by
      rw [show S = _ from rfl, sum_filter]
      refine sum_congr rfl fun k _ => ?_
      by_cases h : r + M*k.val < M*T-D <;> simp [early, h]
    _ ≤ ∑ _k ∈ S, (2 * Real.log ((M*T:ℕ):ℝ))^2 := by
      exact sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hf k) _
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show S.card ≤ D from tail_card hr))
        (sq_nonneg _)

theorem tail_eventually (M : ℕ) (hM : 0 < M) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ D : ℕ, D ≤ ⌊((M*T:ℕ):ℝ)^(0.8:ℝ)⌋₊ →
      (D:ℝ) * (2 * Real.log ((M*T:ℕ):ℝ))^2 / (T:ℝ) ≤ ε := by
  have hgo : Tendsto (fun T : ℕ => ((M*T:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (fun T => Nat.le_mul_of_pos_left T hM) tendsto_id)
  have h := ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<0.2)).comp_tendsto
    hgo).bound (show 0 < ε / (4 * (M:ℝ)) by positivity)
  filter_upwards [eventually_ge_atTop 1, h] with T ht hlog
  intro D hD
  have hN : 0 < ((M*T:ℕ):ℝ) := by positivity
  have hD' : (D:ℝ) ≤ ((M*T:ℕ):ℝ)^(0.8:ℝ) :=
    (Nat.cast_le.mpr hD).trans (Nat.floor_le (by positivity))
  simp only [Function.comp_apply, Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log ((M*T:ℕ):ℝ))),
    abs_of_pos (Real.rpow_pos_of_pos hN (0.2:ℝ))] at hlog
  apply (div_le_iff₀ (by positivity : 0 < (T:ℝ))).mpr
  calc
    _ = (D:ℝ) * (4 * Real.log ((M*T:ℕ):ℝ)^2) := by ring
    _ ≤ ((M*T:ℕ):ℝ)^(0.8:ℝ) *
        (4 * (ε/(4*(M:ℝ)) * ((M*T:ℕ):ℝ)^(0.2:ℝ))) := by gcongr
    _ = (4 * (ε / (4 * (M:ℝ)))) * (((M*T:ℕ):ℝ)^(0.8:ℝ) *
        ((M*T:ℕ):ℝ)^(0.2:ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hN, show (0.8:ℝ)+0.2=1 by norm_num, Real.rpow_one, Nat.cast_mul]
      field_simp

end High
end GBLin.Fiber

end

end

/- FiberHighCompare -/
section

/-! The discrete gate costs a factor of four and the continuous comparison
costs a further factor of two, with a quadratic error in the omitted part. -/

noncomputable section
open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

namespace GBLin.Fiber.High

private theorem sq_split (u v : ℂ) : ‖u‖^2 ≤ 2 * ‖v‖^2 + 2 * ‖u-v‖^2 := by
  have hu : ‖u‖ ≤ ‖v‖ + ‖u-v‖ := by
    simpa only [add_sub_cancel] using norm_add_le v (u-v)
  exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans
    (by nlinarith [sq_nonneg (‖v‖ - ‖u-v‖)])

theorem discrete {T : ℕ} [NeZero T] (x : ZMod T → ℝ) (hx : ∀ j, x j ∈ Set.Icc (0:ℝ) 1)
    (p : Polynomial ℝ)
    (hp : ∀ a ∈ Set.Icc (0:ℝ) 1, 0 ≤ p.eval a ∧ p.eval a ≤ 1)
    (hh : ∀ a ∈ Set.Icc (5221/10000:ℝ) 1, 1/2 ≤ p.eval a)
    (f u : ZMod T → ℂ) :
    (∑ j : ZMod T with (5221:ℝ)/10000 < x j, ‖coef f j‖^2) ≤
      4 * (∑ j : ZMod T, p.eval (x j) * ‖coef u j‖^2) + 2 * (𝔼 k, ‖(f-u) k‖^2) := by
  rw [parseval, mul_sum, mul_sum, ← sum_add_distrib, sum_filter]
  refine sum_le_sum fun j _ => ?_
  split
  · rename_i hj
    rw [coef_sub]
    have hg := mul_le_mul_of_nonneg_right (hh _ ⟨hj.le, (hx j).2⟩) (sq_nonneg ‖coef u j‖)
    linarith [sq_split (coef f j) (coef u j)]
  · have hp0 := (hp _ (hx j)).1
    positivity

theorem gate {x : ℝ → ℝ} (hx : Continuous x) (hr : ∀ t, x t ∈ Set.Icc (0:ℝ) 1)
    (p : Polynomial ℝ)
    (hp : ∀ a ∈ Set.Icc (0:ℝ) 1, 0 ≤ p.eval a ∧ p.eval a ≤ 1)
    {b : ℝ} (hb : 0 ≤ b)
    (hl : ∀ a ∈ Set.Icc (0:ℝ) (52205/100000:ℝ), p.eval a ≤ b)
    (f u : ℝ → ℂ) (hf : Continuous f) (hu : Continuous u) :
    (∫ t in Set.Ioc (0:ℝ) 1, p.eval (x t) * ‖u t‖^2) ≤
      2 * (∫ t in Set.Ioc (0:ℝ) 1 ∩ {t | (52205:ℝ)/100000 < x t}, ‖f t‖^2) +
      2*b * (∫ t in Set.Ioc (0:ℝ) 1, ‖f t‖^2) +
      2 * (∫ t in Set.Ioc (0:ℝ) 1, ‖f t-u t‖^2) := by
  let A := {t | (52205:ℝ)/100000 < x t}
  let I := Set.Ioc (0:ℝ) 1
  have ha : MeasurableSet A := measurableSet_lt measurable_const hx.measurable
  have hfi : IntegrableOn (fun t => ‖f t‖^2) I :=
    (hf.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hvi : IntegrableOn (fun t => ‖f t-u t‖^2) I :=
    ((hf.sub hu).norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hpi : IntegrableOn (fun t => p.eval (x t) * ‖u t‖^2) I :=
    ((p.continuous.comp hx).mul (hu.norm.pow 2)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  let F := fun t => ‖f t‖^2
  have h1 : IntegrableOn (fun t => 2 * A.indicator F t) I := (hfi.indicator ha).const_mul _
  have h2 : IntegrableOn (fun t => 2*b * F t) I := hfi.const_mul _
  have h3 : IntegrableOn (fun t => 2 * ‖f t-u t‖^2) I := hvi.const_mul _
  refine le_trans (b := ∫ t in I, 2 * A.indicator F t + 2*b * F t + 2 * ‖f t-u t‖^2) ?_ ?_
  · refine setIntegral_mono_on hpi ((h1.add h2).add h3) measurableSet_Ioc fun t _ => ?_
    obtain ⟨hp0,hp1⟩ := hp _ (hr t)
    have hs : ‖u t‖^2 ≤ 2 * F t + 2 * ‖f t-u t‖^2 := by
      simpa only [F, norm_sub_rev (u t)] using sq_split (u t) (f t)
    have hF : 0 ≤ F t := sq_nonneg _
    have hF' : p.eval (x t) * F t ≤ A.indicator F t + b * F t := by
      by_cases ht : t ∈ A
      · rw [Set.indicator_of_mem ht]
        exact (mul_le_of_le_one_left hF hp1).trans (le_add_of_nonneg_right (mul_nonneg hb hF))
      · rw [Set.indicator_of_notMem ht, zero_add]
        exact mul_le_mul_of_nonneg_right (hl _ ⟨(hr t).1, le_of_not_gt ht⟩) hF
    have hV := mul_le_of_le_one_left (sq_nonneg ‖f t-u t‖) hp1
    linarith only [hF', hV, mul_le_mul_of_nonneg_left hs hp0]
  · have h12 : IntegrableOn (fun t => 2 * A.indicator F t + 2*b * F t) I := h1.add h2
    rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul,
      integral_const_mul, integral_const_mul, setIntegral_indicator ha]

end GBLin.Fiber.High

end

end

/- FiberCutoff -/
section

/-!
A polynomial separating the two spectral thresholds. The powers are chosen
so that the upper threshold already gives a success probability of at least
one half and the lower threshold contributes exponentially little in k.
-/

namespace GBLin.Fiber

open Filter Polynomial
open scoped Topology

noncomputable section

private def repeats (k : ℕ) : ℕ := ⌈(10000 / 5221 : ℝ)^k⌉₊

private def pass (k : ℕ) : Polynomial ℝ :=
  1 - (1 - X ^ k) ^ repeats k

private theorem pass_eval (k : ℕ) (x : ℝ) :
    (pass k).eval x = 1 - (1 - x ^ k) ^ repeats k := by
  simp [pass]

private theorem pass_range (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ (pass k).eval x ∧ (pass k).eval x ≤ 1 := by
  have h0 : 0 ≤ 1 - x ^ k := sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2)
  have h1 : 1 - x ^ k ≤ 1 := sub_le_self _ (pow_nonneg hx.1 k)
  rw [pass_eval]
  exact ⟨sub_nonneg.mpr (pow_le_one₀ h0 h1), sub_le_self _ (pow_nonneg h0 _)⟩

private theorem pass_high (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (5221 / 10000 : ℝ) 1) :
    1/2 ≤ (pass k).eval x := by
  have hx0 : 0 ≤ x := (by norm_num : (0:ℝ) ≤ 5221 / 10000).trans hx.1
  have hy : 0 ≤ x ^ k := pow_nonneg hx0 _
  have hz : 0 ≤ 1 - x ^ k := sub_nonneg.mpr (pow_le_one₀ hx0 hx.2)
  have hl : 1 ≤ (repeats k:ℝ) * x ^ k := by
    calc
      _ ≤ ((10000 / 5221 : ℝ) * x) ^ k := one_le_pow₀ (by linarith [hx.1])
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hy
  have hb : 2 ≤ (1 + x ^ k) ^ repeats k :=
    (by linarith only [hl] : 2 ≤ 1 + (repeats k:ℝ) * x ^ k).trans
      (one_add_mul_le_pow (by linarith only [hy]) _)
  have hprod : 2 * (1 - x ^ k) ^ repeats k ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hb (pow_nonneg hz _)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by positivity) hz) (by nlinarith [sq_nonneg (x^k)])
  rw [pass_eval]
  linarith only [hprod]

private theorem pass_low (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (52205/100000:ℝ)) :
    (pass k).eval x ≤ 2 * ((10000/5221:ℝ) * (52205/100000)) ^ k := by
  have h1 : x ≤ 1 := hx.2.trans (by norm_num)
  have hy : x ^ k ≤ 1 := pow_le_one₀ hx.1 h1
  have hp : 1 ≤ (10000/5221:ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hu : (repeats k:ℝ) ≤ 2 * (10000/5221:ℝ)^k :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ (10000/5221:ℝ)^k)).le.trans (by linarith)
  calc
    _ ≤ (repeats k:ℝ) * x ^ k := by
      have hb := one_add_mul_le_pow (show -2 ≤ -(x ^ k) by linarith) (repeats k)
      rw [pass_eval, sub_eq_add_neg 1 (x^k)]
      linarith
    _ ≤ 2 * (10000/5221:ℝ)^k * (52205/100000:ℝ)^k :=
      mul_le_mul hu (pow_le_pow_left₀ hx.1 hx.2 _) (pow_nonneg hx.1 _) (by positivity)
    _ = _ := by rw [mul_pow, mul_assoc]

private theorem pass_degree (k : ℕ) : (pass k).natDegree ≤ 2 ^ (k+k) := by
  have hl : repeats k ≤ 2 ^ k := by
    apply Nat.ceil_le.mpr
    push_cast
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hs : (1 - (X : Polynomial ℝ)^k).natDegree ≤ k := by
    refine (natDegree_sub_le _ _).trans ?_
    simp
  unfold pass
  refine (natDegree_sub_le _ _).trans ?_
  rw [natDegree_one, natDegree_pow, pow_add]
  exact max_le (Nat.zero_le _) (Nat.mul_le_mul hl (hs.trans Nat.lt_two_pow_self.le))

private theorem log_size {N k : ℕ} (hn : 1 ≤ N) (hk : k = Nat.log 2 N / 5) (hk1 : 1 ≤ k) :
    Real.log N ≤ 10 * (k:ℝ) := by
  have ht : (N:ℝ) ≤ 2 ^ (Nat.log 2 N + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have hb : ((Nat.log 2 N + 1 : ℕ):ℝ) ≤ 10 * (k:ℝ) := by
    exact_mod_cast (show Nat.log 2 N + 1 ≤ 10*k by omega)
  have hlog := Real.log_le_log (by positivity) ht
  rw [Real.log_pow] at hlog
  exact hlog.trans ((mul_le_of_le_one_right (by positivity)
    (by linarith [Real.log_two_lt_d9] : Real.log 2 ≤ 1)).trans hb)

private theorem degree_budget {N k L : ℕ} (hn : 1 ≤ N) (hk : k = Nat.log 2 N / 5)
    (hL : (2:ℝ)^L ≤ (N:ℝ)^(0.2805:ℝ)) :
    2^L * (pass k).natDegree ≤ ⌊(N:ℝ)^(0.8:ℝ)⌋₊ := by
  have ht : (2:ℝ) ^ (5*k) ≤ N := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 5*k ≤ Nat.log 2 N by omega)).trans (Nat.pow_log_le_self 2 (by omega : N ≠ 0))
  have hr : (2:ℝ)^(k+k) ≤ (N:ℝ)^(0.4:ℝ) := by
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) ht (by norm_num : (0:ℝ) ≤ 0.4))
    rw [← Real.rpow_natCast_mul (by norm_num)]
    rw [show ((5 * k : ℕ) : ℝ) * 0.4 = ((k+k:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast]
  refine (Nat.mul_le_mul_left _ (pass_degree k)).trans (Nat.le_floor ?_)
  push_cast
  refine (mul_le_mul hL hr (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_add (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)

theorem cutoff (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, (2:ℝ)^L ≤ (N:ℝ)^(0.2805:ℝ) →
      ∃ p : Polynomial ℝ, 2^L * p.natDegree ≤ ⌊(N:ℝ)^(0.8:ℝ)⌋₊ ∧
        (∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ p.eval x ∧ p.eval x ≤ 1) ∧
        (∀ x ∈ Set.Icc (5221/10000:ℝ) 1, 1/2 ≤ p.eval x) ∧
        (∀ x ∈ Set.Icc (0:ℝ) (52205/100000:ℝ), p.eval x * (Real.log N)^2 ≤ ε) := by
  let r : ℝ := (10000/5221) * (52205/100000)
  have hlim : Tendsto (fun k : ℕ => (k:ℝ)^2 * r ^ k) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 2 (by unfold r; norm_num) (by unfold r; norm_num)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hlim.eventually_lt_const (show 0 < ε/200 by positivity))
  filter_upwards [eventually_ge_atTop (2^(5*(K+1)):ℕ), eventually_ge_atTop (1:ℕ)]
    with N hN hn L hL
  let k := Nat.log 2 N / 5
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hN
  have hk : K+1 ≤ k := by unfold k; omega
  refine ⟨pass k, degree_budget hn rfl hL, fun _ => pass_range k, fun _ => pass_high k, ?_⟩
  intro x hx
  calc
    _ ≤ 2 * r^k * (10 * (k:ℝ))^2 :=
      mul_le_mul (pass_low k hx)
        (pow_le_pow_left₀ (Real.log_natCast_nonneg _) (log_size hn rfl (by omega : 1 ≤ k)) 2)
        (sq_nonneg _) (by unfold r; positivity)
    _ = 200 * ((k:ℝ)^2 * r^k) := by ring
    _ ≤ ε := by
      rw [mul_comm 200]
      exact ((lt_div_iff₀ (by norm_num : (0:ℝ) < 200)).mp (hK k (by omega))).le

end
end GBLin.Fiber

end

/- FiberHigh -/
section

/-! Transfer the discrete high-frequency sum to the open pressure threshold.
Removing a short terminal segment leaves the Fourier bandwidth required by
the polynomial cutoff. The two Parseval identities control the removed mass. -/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators

namespace GBLin.Fiber
namespace High

private theorem losses {H S V U F G A b t ε : ℝ}
    (ht : 0 < t) (he : 0 < ε) (ha : 0 ≤ A)
    (h1 : H ≤ 4*S + 2*V) (h2 : (1/t)*U = S)
    (h3 : U ≤ 2*A + 2*b*F + 2*G) (h4 : (1/t)*G = V)
    (h5 : V ≤ ε/40) (h6 : b*((1/t)*F) ≤ ε/16) :
    H ≤ ε + 16/t*A := by
  have h3' := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1/t)
  have ha' := mul_nonneg (by positivity : 0 ≤ 1/t) ha
  rw [show 16/t = 16*(1/t) by ring]
  linarith only [he, h1, h2, h3', h4, h5, h6, ha']

private theorem xx_mem {d m : ℕ} [NeZero d] [NeZero m] (t : ℝ) :
    Pressure.xx d m t ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨expect_nonneg (fun _ _ => sq_nonneg _), expect_le univ_nonempty fun a _ => ?_⟩
  apply pow_le_one₀ (norm_nonneg _)
  unfold Pressure.zz
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun i _ => ?_)
  exact (Complex.norm_exp_ofReal_mul_I _).le

theorem compare {T M d m r : ℕ} [NeZero T] [NeZero d] [NeZero m]
    (hM : 0 < M) (hd : ∀ (a : Fin d) (i : Fin m), M ∣ 2^(a.val+1)*(2^(d*i.val)-1))
    (hr : r < M) (hN : 1 < ((M*T:ℕ):ℝ)) {ε : ℝ} (hε : 0 < ε)
    (p : Polynomial ℝ)
    (hp : ∀ a ∈ Set.Icc (0:ℝ) 1, 0 ≤ p.eval a ∧ p.eval a ≤ 1)
    (hh : ∀ a ∈ Set.Icc (5221/10000:ℝ) 1, 1/2 ≤ p.eval a)
    (hl : ∀ a ∈ Set.Icc (0:ℝ) (52205/100000:ℝ),
      p.eval a * Real.log ((M*T:ℕ):ℝ)^2 ≤ ε/64)
    (hcost : ((2^(d*m)*p.natDegree:ℕ):ℝ) * (2 * Real.log ((M*T:ℕ):ℝ))^2 / (T:ℝ) ≤ ε/40)
    (f : ZMod T → ℂ) (hf : ∀ k, ‖f k‖ ≤ 2 * Real.log ((M*T:ℕ):ℝ)) :
    (∑ j : ZMod T with (5221:ℝ)/10000 < CP.density phase (shifts T M d m) j, ‖coef f j‖^2) ≤
      ε + 16/(T:ℝ) * (∫ t in Set.Ioc (0:ℝ) 1 ∩ {t | (52205:ℝ)/100000 < Pressure.xx d m t},
        ‖polySum M r f t‖^2) := by
  let D := 2^(d*m)*p.natDegree
  let u := early M r D f
  let L := Real.log ((M*T:ℕ):ℝ)
  let b := (ε/64) / L^2
  have hL : 0 < L := Real.log_pos hN
  have hb : 0 ≤ b := by unfold b; positivity
  have hp' : ∀ a ∈ Set.Icc (0:ℝ) (52205/100000:ℝ), p.eval a ≤ b :=
    fun a ha => (le_div_iff₀ (by positivity : 0 < L^2)).mpr (hl a ha)
  have hx : Continuous (Pressure.xx d m) := by
    exact Complex.continuous_re.comp (Band.pressure hd).continuous
  have ha : 0 ≤ ∫ t in Set.Ioc (0:ℝ) 1 ∩ {t | (52205:ℝ)/100000 < Pressure.xx d m t},
      ‖polySum M r f t‖^2 := integral_nonneg (fun _ => sq_nonneg _)
  have h1 := discrete _ (CP.density_range (h := shifts T M d m) phase phase_waves) p hp hh f u
  have h2 := sample_eq hM hd hr u p (fun k hk => early_support f k hk)
  rw [intervalIntegral.integral_of_le zero_le_one] at h2
  have h3 := gate hx xx_mem p hp hb hp' _ _ (continuous_polySum M r f) (continuous_polySum M r u)
  have h4 := polySum_integral hM hd hr (f-u)
  simp_rw [polySum_sub] at h4
  have h5 := (tail_mass hr D f hf).trans hcost
  have h6 : b * ((1/(T:ℝ)) * (∫ t in Set.Ioc (0:ℝ) 1, ‖polySum M r f t‖^2)) ≤ ε/16 := by
    rw [polySum_integral hM hd hr]
    calc
      _ ≤ b * (2*L)^2 := mul_le_mul_of_nonneg_left
        (expect_le univ_nonempty fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hf k) _) hb
      _ = ε/16 := by unfold b; field_simp; ring
  exact losses (by exact_mod_cast NeZero.pos T : 0 < (T:ℝ)) hε ha h1 h2 h3 h4 h5 h6

end High

theorem high_bound (M d : ℕ) [NeZero d] (hM : 0 < M) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ [NeZero T] (m : ℕ) [NeZero m] (r : ℕ), r < M →
      (∀ (a : Fin d) (i : Fin m), M ∣ 2^(a.val+1)*(2^(d*i.val)-1)) →
      (2:ℝ)^(d*m) ≤ ((M*T:ℕ):ℝ)^(0.2805:ℝ) →
      ∀ f : ZMod T → ℂ, (∀ k, ‖f k‖ ≤ 2 * Real.log ((M*T:ℕ):ℝ)) →
        (∑ j : ZMod T with (5221:ℝ)/10000 < CP.density phase (shifts T M d m) j, ‖coef f j‖^2) ≤
          ε + 16/(T:ℝ) * (∫ t in Set.Ioc (0:ℝ) 1 ∩ {t | (52205:ℝ)/100000 < Pressure.xx d m t},
            ‖polySum M r f t‖^2) := by
  have hgo : Tendsto (fun T : ℕ => M*T) atTop atTop :=
    tendsto_atTop_mono (fun T => Nat.le_mul_of_pos_left T hM) tendsto_id
  filter_upwards [hgo.eventually (cutoff (ε/64) (by positivity)),
    hgo.eventually (eventually_gt_atTop 1), High.tail_eventually M hM (ε/40) (by positivity)]
    with T hcut hn htail _ m _ r hr hd hpow f hf
  obtain ⟨p,hD,hp,hh,hl⟩ := hcut (d*m) hpow
  exact High.compare hM hd hr (by exact_mod_cast hn) hε p hp hh hl (htail _ hD) f hf

end GBLin.Fiber

end

end
