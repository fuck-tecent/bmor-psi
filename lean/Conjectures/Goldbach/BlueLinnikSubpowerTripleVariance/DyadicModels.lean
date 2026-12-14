import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ArcSteps
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.DyadicCore
import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.SteppedParseval

/- LongGridStep -/
section

/-!
The two elementary lower bounds for the geometric sum are adapted from
LinnikK3GrhOutsideL2Mass.DyadicWindow by kronos-00,
commit 09cbd2520500f71cdb405e82a8133da1037483d6. A single stepped estimate below
works simultaneously around all rational points with a given denominator.
-/

namespace GBLin.LongArc
open Finset MeasureTheory LinnikK3Outside.SteppedVariance
open scoped Interval

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma pow_sub_one_le (t : ℝ) (j : ℕ) :
    ‖phase t ^ j - 1‖ ≤ (j : ℝ) * ‖phase t - 1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, show phase t ^ j * phase t - 1 =
      phase t ^ j * (phase t - 1) + (phase t ^ j - 1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, norm_phase, one_pow, one_mul, Nat.cast_succ]
    linarith

private lemma half_le_norm_B (H : ℕ) (t : ℝ) (ht : (H : ℝ) * ‖phase t - 1‖ ≤ 1 / 2) :
    (H : ℝ) / 2 ≤ ‖B H t‖ := by
  have hsum : ‖B H t - (H : ℂ)‖ ≤ (H : ℝ) / 2 := by
    unfold B
    rw [show (H : ℂ) = ∑ j ∈ range H, (1 : ℂ) by simp, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range H, (1 / 2 : ℝ) := by
        refine sum_le_sum fun j hj => (pow_sub_one_le t j).trans ?_
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hj).le) (norm_nonneg _)).trans ht
      _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]
  have hh : ‖(H : ℂ)‖ ≤ ‖B H t‖ + ‖B H t - (H : ℂ)‖ := by
    convert norm_sub_le (B H t) (B H t - (H : ℂ)) using 1
    ring_nf
  simp at hh
  linarith

private lemma phase_err (x : ℝ) : ‖phase x - 1‖ ≤ 8 * ‖(x : AddCircle (1:ℝ))‖ := by
  have he : phase (round x : ℝ) = 1 := by
    unfold phase
    convert Complex.exp_int_mul_two_pi_mul_I (round x) using 2
    push_cast
    ring
  have hh : phase x = phase (x - (round x : ℝ)) := by
    rw [← mul_one (phase (x - (round x : ℝ))), ← he, ← phase_add, sub_add_cancel]
  rw [hh, UnitAddCircle.norm_eq]
  unfold phase
  rw [mul_comm _ Complex.I]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (x - (round x : ℝ)))).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

theorem step_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N q J : ℕ, 0 < q → 0 < J → q * J ≤ N →
      ∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Ioc (0:ℝ) 1 →
      (∀ t ∈ A, ‖(((q:ℝ)*t:ℝ) : AddCircle (1:ℝ))‖ ≤ 1/(16*(J:ℝ))) →
      (∫ t in A, ‖E N q t‖^2) ≤ C * (N:ℝ) * logScale N ^ 5 / J := by
  obtain ⟨C, hC, hv⟩ := stepped_variance (New.zeros_on_line New.grh)
  refine ⟨4 * C, by positivity, ?_⟩
  intro N q J hq hJ hqJ A hm ha h
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  have hb (t : ℝ) (ht : t ∈ A) : (J:ℝ) / 2 ≤ ‖B J (-(q:ℝ) * t)‖ := by
    rw [neg_mul, norm_B_neg]
    apply half_le_norm_B
    refine (mul_le_mul_of_nonneg_left ((phase_err _).trans
      (mul_le_mul_of_nonneg_left (h t ht) (by norm_num))) hj.le).trans_eq ?_
    field_simp
    ring
  let f (t : ℝ) := ‖E N q t * B J (-(q:ℝ) * t)‖^2
  have he : Continuous (E N q) := continuous_sharpSum _ _
  have hf : Continuous f := by
    unfold f
    have := continuous_B J
    fun_prop
  have hi : IntegrableOn f (Set.Ioc (0:ℝ) 1) := hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hi' : IntegrableOn (fun t => ((J:ℝ) / 2)^2 * ‖E N q t‖^2) A :=
    (continuous_const.mul (he.norm.pow 2)).integrableOn_Icc.mono_set
      (ha.trans Set.Ioc_subset_Icc_self)
  have hvar := hv N q J hq hJ hqJ
  rw [intervalIntegral.integral_of_le zero_le_one] at hvar
  apply (mul_le_mul_iff_right₀ (show 0 < ((J:ℝ) / 2)^2 by positivity)).mp
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ t in A, f t := by
      apply setIntegral_mono_on hi' (hi.mono_set ha) hm
      intro t ht
      dsimp only [f]
      rw [norm_mul, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hb t ht) 2)
        (sq_nonneg _)
    _ ≤ ∫ t in Set.Ioc (0:ℝ) 1, f t :=
      setIntegral_mono_set hi (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ ha)
    _ ≤ _ := hvar.trans_eq (by field_simp; ring)

end
end GBLin.LongArc

end

/- LongGeomDefs -/
section

/-! Periodic poles and the common squared tail majorant. The reduction of
integer numerators in pole_le_tails_int follows LaplacePower.center_lift
in Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMeanSquarePower. -/

namespace GBLin.LongArc
open Filter Finset MeasureTheory GoldbachLiLiuCanonicalPrefix LinnikK3Outside.SteppedVariance
open scoped Classical

noncomputable section

def pole (N q : ℕ) (u : ℝ) : ℂ :=
  principalBase q * sharpSum N (fun _ => 1) u

def tails (N : ℕ) (t : ℝ) : ℝ :=
  ∑ q ∈ Q N, ∑ a ∈ openNumerators q, ‖pole N q (t - (a:ℝ)/q)‖ ^ 2

theorem pole_continuous (N q : ℕ) : Continuous (pole N q) :=
  continuous_const.mul (continuous_sharpSum _ _)

theorem tails_continuous (N : ℕ) : Continuous (tails N) := by
  unfold tails
  exact continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun a _ =>
    (((pole_continuous N q).comp (continuous_id.sub continuous_const)).norm.pow 2)

theorem pole_le_tails {N q a : ℕ} (hq : q ∈ Q N) (ha : a ∈ openNumerators q) (t : ℝ) :
    ‖pole N q (t - (a:ℝ)/q)‖ ^ 2 ≤ tails N t := by
  unfold tails
  refine le_trans ?_ (single_le_sum (f := fun j => ∑ i ∈ openNumerators j,
    ‖pole N j (t - (i:ℝ)/j)‖ ^ 2) (fun j _ => sum_nonneg (fun _ _ => sq_nonneg _)) hq)
  exact single_le_sum (f := fun i : ℕ => ‖pole N q (t - (i:ℝ)/q)‖ ^ 2) (fun _ _ => sq_nonneg _) ha

theorem sharp_periodic (N : ℕ) (f : ℕ → ℝ) : Function.Periodic (sharpSum N f) 1 := by
  intro t
  apply sum_congr rfl
  intro n _
  have h : phase (n:ℝ) = 1 := by
    unfold phase
    push_cast
    rw [show 2 * (Real.pi:ℂ) * (n:ℂ) * Complex.I = n * (2 * (Real.pi:ℂ) * Complex.I) by ring,
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [mul_add, mul_one, phase_add, h, mul_one]

theorem pole_periodic (N q : ℕ) : Function.Periodic (pole N q) 1 := by
  intro t
  rw [pole, pole, sharp_periodic N (fun _ => 1) t]

theorem Q_pos {N q : ℕ} (hq : q ∈ Q N) : 0 < q :=
  (mem_Icc.mp (mem_filter.mp hq).1).1

theorem Q_le {N q : ℕ} (hq : q ∈ Q N) : q ≤ cap N :=
  (mem_Icc.mp (mem_filter.mp hq).1).2

theorem tails_nonneg (N : ℕ) (t : ℝ) : 0 ≤ tails N t :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem pole_le_tails_int (N : ℕ) {q : ℕ} (hq : q ∈ Q N) {a : ℤ}
    (ha : a.natAbs.Coprime q) (t : ℝ) :
    ‖pole N q (t - (a:ℝ)/q)‖ ^ 2 ≤ tails N t := by
  let r := a % (q:ℤ)
  have hqz : (0:ℤ) < q := by exact_mod_cast Q_pos hq
  have hqr : (0:ℝ) < q := by exact_mod_cast Q_pos hq
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hqz.ne'
  have hr : (r.natAbs:ℤ) = r := Int.natAbs_of_nonneg hr0
  have hlt : r.natAbs < q := by
    exact_mod_cast hr.trans_lt (show r < q from Int.emod_lt_of_pos _ hqz)
  have hcop : r.natAbs.Coprime q := (Int.gcd_emod a (q:ℤ)).trans ha
  have he : (r.natAbs:ℝ) = (r:ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) hr
  have hsum : (r:ℝ)+(q:ℝ)*((a/(q:ℤ):ℤ):ℝ) = a := by
    exact_mod_cast Int.emod_add_mul_ediv a (q:ℤ)
  have heq : t - (a:ℝ)/q = (t - (r.natAbs:ℝ)/q) + (-(a/(q:ℤ)) : ℤ) • (1:ℝ) := by
    rw [zsmul_eq_mul, mul_one, Int.cast_neg, he]
    field_simp
    linarith
  rw [heq, (pole_periodic N q).zsmul]
  exact pole_le_tails hq (mem_filter.mpr ⟨mem_range.mpr hlt,hcop⟩) t

end
end GBLin.LongArc

end

/- LongGeomShift -/
section

/-! The maximum denominator of the translates by thirds is the only
denominator cutoff used here. The common radius is independent of the
representative or of the fraction after cancellation. -/

namespace GBLin.LongArc
open Filter Finset MeasureTheory GoldbachLiLiuCanonicalPrefix GoldbachLiLiuThirdArc
open scoped Classical

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def centralArc (N : ℕ) (c : ℝ) : Set ℝ :=
  {t : ℝ | ‖((t - c : ℝ) : AddCircle (1:ℝ))‖ ≤ rad N}

def denArc (N q : ℕ) : Set ℝ :=
  ⋃ a ∈ openNumerators q, centralArc N ((a:ℝ) / q)

theorem mem_denArc {N q : ℕ} {t : ℝ} : t ∈ denArc N q ↔
    ∃ a ∈ openNumerators q, t ∈ centralArc N ((a:ℝ) / q) := by
  simp only [denArc, Set.mem_iUnion, exists_prop]

theorem maj_eq (N : ℕ) : maj N = ⋃ q ∈ Q N, denArc N q := by
  ext t
  simp only [maj, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, mem_denArc, centralArc]

theorem centralArc_measurable (N : ℕ) (c : ℝ) : MeasurableSet (centralArc N c) :=
  (isClosed_le (((AddCircle.continuous_mk' (1:ℝ)).comp
    (continuous_id.sub (continuous_const (y := c)))).norm) continuous_const).measurableSet

theorem denArc_measurable (N q : ℕ) : MeasurableSet (denArc N q) :=
  MeasurableSet.biUnion (openNumerators q).countable_toSet fun _ _ =>
    centralArc_measurable N _

theorem maj_measurable (N : ℕ) : MeasurableSet (maj N) := by
  rw [maj_eq]
  exact MeasurableSet.biUnion (Q N).countable_toSet fun q _ => denArc_measurable N q

theorem centralArc_periodic (N : ℕ) (c : ℝ) :
    Function.Periodic (fun t => t ∈ centralArc N c) 1 := by
  intro t
  simp only [centralArc, Set.mem_ofPred_eq, add_sub_right_comm t (1:ℝ) c,
    AddCircle.coe_add_period]

private theorem reduced_shift {N D : ℕ} (hD : 0 < D) (hD3 : 3 ∣ D)
    (hDN : D ≤ cap N) (n : ℕ) :
    ∃ q ∈ Q N, ∃ a ∈ openNumerators q, (((a:ℝ)/q : ℝ) : AddCircle (1:ℝ)) =
      (((n:ℝ)/D : ℝ) : AddCircle (1:ℝ)) := by
  let x := n % D
  let g := x.gcd D
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hD
  have hx : g ∣ x := Nat.gcd_dvd_left x D
  have hd : g ∣ D := Nat.gcd_dvd_right x D
  have hq : 0 < D/g := Nat.div_pos (Nat.le_of_dvd hD hd) hg
  have hqd := Nat.div_dvd_of_dvd hd
  have hle : D/g ≤ cap N := (Nat.le_of_dvd hD hqd).trans hDN
  have hm : maxDenominator (D/g) ≤ cap N := by
    unfold maxDenominator
    split_ifs with h3
    · exact hle
    · exact (Nat.le_of_dvd hD (((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr
          h3).mul_dvd_of_dvd_of_dvd hD3 hqd)).trans hDN
  have hlt : x/g < D/g := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le g)
    rw [Nat.div_mul_cancel hx, Nat.div_mul_cancel hd]
    exact Nat.mod_lt _ hD
  refine ⟨D/g, mem_filter.mpr ⟨mem_Icc.mpr ⟨hq, hle⟩, hm⟩, x/g, mem_filter.mpr
    ⟨mem_range.mpr hlt, Nat.coprime_div_gcd_div_gcd hg⟩, ?_⟩
  have hg' : (g:ℝ) ≠ 0 := by positivity
  have hdecomp : (x:ℝ) + (D:ℝ) * ((n / D : ℕ) : ℝ) = n := by
    exact_mod_cast Nat.mod_add_div n D
  have hv : (n:ℝ)/D = (((x/g:ℕ):ℝ) / (D/g:ℕ)) + (n/D:ℕ) • (1:ℝ) := by
    rw [Nat.cast_div hx hg', Nat.cast_div hd hg', nsmul_eq_mul, mul_one]
    field_simp
    linarith
  rw [hv, AddCircle.coe_add, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero, add_zero]

private theorem mem_maj_add {N : ℕ} {t : ℝ} (ht : t ∈ maj N) : t + 1/3 ∈ maj N := by
  obtain ⟨q,hq,a,ha,ht⟩ := ht
  have hqp := Q_pos hq
  have hcop : a.Coprime q := (mem_filter.mp ha).2
  have hD := hqp.trans_le (max_denominator q a hcop).1
  have hD3 : 3 ∣ maxDenominator q := by
    unfold maxDenominator
    split_ifs with h
    · exact h
    · exact dvd_mul_right _ _
  obtain ⟨n,hn⟩ := (max_denominator q a hcop).2.2.1 1
  obtain ⟨q',hq',a',ha',he⟩ := reduced_shift hD hD3 (mem_filter.mp hq).2 n
  have hp : (a:ℝ)/q + 1/3 = (n:ℝ)/(maxDenominator q) := by
    have hr : (3*(a:ℝ)+1*q)*maxDenominator q = 3*q*n := by exact_mod_cast hn
    field_simp
    linarith
  refine ⟨q',hq',a',ha',?_⟩
  rw [AddCircle.coe_sub, he, ← AddCircle.coe_sub, ← hp, add_sub_add_right_eq_sub]
  exact ht

theorem maj_periodic (N : ℕ) : Function.Periodic (fun t : ℝ => t ∈ maj N) (1/3) := by
  intro t
  apply propext
  constructor
  · intro h
    have H := mem_maj_add (mem_maj_add h)
    rw [show t + 1/3 + 1/3 + 1/3 = t + 1 by ring] at H
    obtain ⟨q,hq,a,ha,hu⟩ := H
    refine ⟨q,hq,a,ha,?_⟩
    rwa [add_sub_right_comm, AddCircle.coe_add_period] at hu
  · exact mem_maj_add

end
end GBLin.LongArc

end

/- LongGeom -/
section

/-! A disjoint family of circular arcs, unfolded in local real coordinates.
The reduced fraction separation proof is adapted from
LinnikK3GrhOutsideL2Mass.KernelSpacing (reduced_fraction_separation)
by kronos-00, commit 09cbd2520500f71cdb405e82a8133da1037483d6. -/

namespace GBLin.LongArc
open Finset Filter MeasureTheory GoldbachLiLiuCanonicalPrefix
open scoped Classical Interval

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem shift_unit {f : ℝ → ℝ} (hp : Function.Periodic f 1) (c : ℝ) :
    (∫ t in Set.Ioc (0:ℝ) 1, f t) =
      ∫ u in Set.Icc (-(1/2:ℝ)) (1/2), f (u+c) := by
  have h := hp.intervalIntegral_add_eq 0 (-(1/2:ℝ)+c)
  rw [zero_add, show -(1/2:ℝ)+c+1 = 1/2+c by ring,
    ← intervalIntegral.integral_comp_add_right, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)] at h
  rw [integral_Icc_eq_integral_Ioc]
  exact h

theorem centralArc_integral {N : ℕ} (hr : rad N ≤ 1/2)
    (c : ℝ) (f : ℝ → ℝ) (hp : Function.Periodic f 1) :
    (∫ t in Set.Ioc (0:ℝ) 1 ∩ centralArc N c, f t) =
      ∫ u in Set.Icc (-rad N) (rad N), f (u+c) := by
  have hper : Function.Periodic ((centralArc N c).indicator f) 1 := by
    intro t
    simp only [Set.indicator, centralArc_periodic N c t, hp t]
  rw [← setIntegral_indicator (centralArc_measurable _ _), shift_unit hper c]
  calc
    _ = ∫ u in Set.Icc (-(1/2:ℝ)) (1/2),
        (Set.Icc (-rad N) (rad N)).indicator (fun x => f (x+c)) u := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      have hx' := (AddCircle.norm_coe_eq_abs_iff (1:ℝ) (x := x) one_ne_zero).mpr
        (by simpa only [abs_one] using abs_le.mpr hx)
      have hm : x+c ∈ centralArc N c ↔ x ∈ Set.Icc (-rad N) (rad N) := by
        simp only [centralArc, Set.mem_ofPred_eq, add_sub_cancel_right, hx', abs_le, Set.mem_Icc]
      simp only [Set.indicator, hm]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Icc,
        Set.inter_eq_self_of_subset_right (Set.Icc_subset_Icc (neg_le_neg hr) hr)]

theorem rad_pos {N : ℕ} (h : 0 < N) : 0 < rad N := by
  unfold rad
  positivity

theorem cap_rpow (N : ℕ) : (cap N:ℝ) ≤ (N:ℝ)^(49997/100000:ℝ) :=
  Nat.floor_le (by positivity)

theorem cap_rad_mul {N : ℕ} (h : 0 < N) :
    rad N * (cap N:ℝ)^2 ≤ 1 / (N:ℝ)^(1/20000:ℝ) := by
  have hn : (0:ℝ) < N := by positivity
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (cap_rpow N) 2) (rad_pos h).le).trans_eq ?_
  rw [rad, div_mul_eq_mul_div, ← Real.rpow_mul_natCast hn.le, ← Real.rpow_add hn,
    div_eq_div_iff hn.ne' (by positivity), ← Real.rpow_add hn]
  norm_num

theorem cap_eventually : ∀ᶠ N : ℕ in atTop, 1 ≤ cap N := by
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  exact Nat.le_floor (Real.one_le_rpow (by exact_mod_cast hN) (by norm_num))

theorem rad_eventually : ∀ᶠ N : ℕ in atTop, 0 < rad N ∧ rad N ≤ 1/2 ∧
    2 * rad N * (cap N:ℝ)^2 < 1 := by
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20000)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_gt_atTop 2), eventually_gt_atTop (0:ℕ),
    cap_eventually] with N h hN hcap
  change 2 < (N:ℝ)^(1/20000:ℝ) at h
  have hsmall := (cap_rad_mul hN).trans_lt (show 1/(N:ℝ)^(1/20000:ℝ) < 1/2 from
    one_div_lt_one_div_of_lt (by norm_num) h)
  have hr := rad_pos hN
  have hc : 1 ≤ (cap N:ℝ)^2 :=
    one_le_pow₀ (by exact_mod_cast hcap)
  exact ⟨hr, (le_mul_of_one_le_right hr.le hc).trans hsmall.le, by linarith⟩

private theorem reduced_fraction_separation {q a q₀ a₀ : ℕ} (hq : 0 < q) (ha : a < q) (hcop : a.Coprime q)
    (hq₀ : 0 < q₀) (ha₀ : a₀ < q₀) (hcop₀ : a₀.Coprime q₀) (hne : (q, a) ≠ (q₀, a₀)) :
    1 / ((q : ℝ) * q₀) ≤ ‖(((a₀ : ℝ) / q₀ - (a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))‖ := by
  rw [AddCircle.norm_eq]
  set m : ℤ := round ((1 : ℝ)⁻¹ * ((a₀ : ℝ) / q₀ - (a : ℝ) / q)) with hm
  set N : ℤ := (a₀ : ℤ) * q - (a : ℤ) * q₀ - m * q * q₀ with hN
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hq₀r : (0 : ℝ) < q₀ := by exact_mod_cast hq₀
  have hval : (a₀ : ℝ) / q₀ - (a : ℝ) / q - (m : ℝ) * 1 = (N : ℝ) / ((q : ℝ) * q₀) := by
    rw [hN]
    push_cast
    field_simp
  rw [hval, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (q : ℝ) * q₀)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hN0 : N ≠ 0 := by
    intro h0
    have hdq : (q : ℤ) ∣ (a : ℤ) * q₀ := ⟨(a₀ : ℤ) - m * q₀, by linear_combination -h0⟩
    have hdq₀ : (q₀ : ℤ) ∣ (a₀ : ℤ) * q := ⟨(a : ℤ) + m * q, by linear_combination h0⟩
    have h1 : q ∣ q₀ := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm (by exact_mod_cast hdq)
    have h2 : q₀ ∣ q := Nat.Coprime.dvd_of_dvd_mul_left hcop₀.symm (by exact_mod_cast hdq₀)
    have h3 : q = q₀ := Nat.dvd_antisymm h1 h2
    subst h3
    have h4 : (q : ℤ) ∣ (a₀ : ℤ) - a := by
      refine ⟨m, ?_⟩
      have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
      apply mul_left_cancel₀ hq'
      linear_combination h0
    have h5 : |(a₀ : ℤ) - a| < q := by
      rw [abs_sub_lt_iff]
      constructor <;> omega
    have h6 := Int.eq_zero_of_abs_lt_dvd h4 h5
    apply hne
    have : a = a₀ := by omega
    rw [this]
  have := Int.one_le_abs hN0
  exact_mod_cast this

theorem centralArc_disjoint {N q q' a a' : ℕ} (hr : 2 * rad N * (cap N:ℝ)^2 < 1)
    (hq : q ∈ Q N) (ha : a ∈ openNumerators q)
    (hq' : q' ∈ Q N) (ha' : a' ∈ openNumerators q') (hne : (q,a) ≠ (q',a')) :
    Disjoint (centralArc N ((a:ℝ)/q)) (centralArc N ((a':ℝ)/q')) := by
  rw [Set.disjoint_left]
  intro t h h'
  have hs := reduced_fraction_separation (Q_pos hq) (mem_range.mp (mem_filter.mp ha).1)
    (mem_filter.mp ha).2 (Q_pos hq') (mem_range.mp (mem_filter.mp ha').1) (mem_filter.mp ha').2 hne
  have hu : ‖(((a':ℝ)/q' - (a:ℝ)/q : ℝ) : AddCircle (1:ℝ))‖ ≤ rad N + rad N := by
    rw [show (a':ℝ)/q' - (a:ℝ)/q = (t-(a:ℝ)/q) - (t-(a':ℝ)/q') by ring,
      AddCircle.coe_sub]
    exact (norm_sub_le _ _).trans (add_le_add h h')
  have hc : (q:ℝ)*q' ≤ (cap N:ℝ)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul (Q_le hq) (Q_le hq')
  have hp : 0 < (q:ℝ)*q' := by exact_mod_cast Nat.mul_pos (Q_pos hq) (Q_pos hq')
  have hh := (div_le_iff₀ hp).mp (hs.trans hu)
  have hrad : 0 ≤ rad N := (norm_nonneg _).trans h
  rw [two_mul] at hr
  exact hr.not_ge (hh.trans (mul_le_mul_of_nonneg_left hc (by positivity)))

theorem denArc_integral {N q : ℕ} (hr : rad N ≤ 1/2)
    (h : 2 * rad N * (cap N:ℝ)^2 < 1) (hq : q ∈ Q N)
    (f : ℝ → ℝ) (hf : Continuous f) (hp : Function.Periodic f 1) :
    (∫ t in Set.Ioc (0:ℝ) 1 ∩ denArc N q, f t) =
      ∑ a ∈ openNumerators q, ∫ β in Set.Icc (-rad N) (rad N), f (β + (a:ℝ)/q) := by
  have hh : Set.Ioc (0:ℝ) 1 ∩ denArc N q =
      ⋃ a ∈ openNumerators q, Set.Ioc (0:ℝ) 1 ∩ centralArc N ((a:ℝ)/q) := by
    simp only [denArc, Set.inter_iUnion]
  rw [hh, integral_biUnion_finset]
  · exact sum_congr rfl fun a _ => centralArc_integral hr _ f hp
  · exact fun _ _ => measurableSet_Ioc.inter (centralArc_measurable _ _)
  · intro a ha b hb hab
    exact (centralArc_disjoint h hq ha hq hb
      (by simpa only [ne_eq, Prod.mk.injEq, true_and] using hab)).mono
        Set.inter_subset_right Set.inter_subset_right
  · exact fun _ _ => hf.integrableOn_Ioc.mono_set Set.inter_subset_left

theorem maj_integral : ∀ᶠ N : ℕ in atTop,
    ∀ (f : ℝ → ℝ), Continuous f → Function.Periodic f 1 →
      (∫ t in Set.Ioc (0:ℝ) 1 ∩ maj N, f t) =
        ∑ q ∈ Q N, ∑ a ∈ openNumerators q,
          ∫ β in Set.Icc (-rad N) (rad N), f (β + (a:ℝ)/q) := by
  filter_upwards [rad_eventually] with N hh f hf hp
  have he : Set.Ioc (0:ℝ) 1 ∩ maj N =
      ⋃ q ∈ Q N, Set.Ioc (0:ℝ) 1 ∩ denArc N q := by
    simp only [maj_eq, Set.inter_iUnion]
  rw [he, integral_biUnion_finset]
  · exact sum_congr rfl fun q hq => denArc_integral hh.2.1 hh.2.2 hq f hf hp
  · exact fun _ _ => measurableSet_Ioc.inter (denArc_measurable _ _)
  · intro q hq q' hq' hne
    apply Set.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨a,ha,ha'⟩ := mem_denArc.mp ht.2
    obtain ⟨b,hb,hb'⟩ := mem_denArc.mp ht'.2
    exact Set.disjoint_left.mp (centralArc_disjoint hh.2.2 hq ha hq' hb
      (fun e => hne (congrArg Prod.fst e))) ha' hb'
  · exact fun _ _ => hf.integrableOn_Ioc.mono_set Set.inter_subset_left

end
end GBLin.LongArc

end

/- LongModelPole -/
section

/-! Squared mass and off-arc tails of the principal pole. The band
estimates and principal base are those of
Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8. -/

namespace GBLin.LongArc
open Finset Filter MeasureTheory GoldbachLiLiuCanonicalPrefix
open LinnikK3Outside.SteppedVariance
open scoped Classical Interval

noncomputable section

theorem openNumerators_card (q : ℕ) : (openNumerators q).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [openNumerators, mem_filter, Nat.coprime_comm]

private theorem band (N q : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) :
    ‖principalBase q‖ ^ 2 * ((N:ℝ) - 1 / (2 * r)) ≤
      (∫ β in Set.Icc (-r) r, ‖pole N q β‖ ^ 2) ∧
    (∫ β in Set.Icc (-r) r, ‖pole N q β‖ ^ 2) ≤
      ‖principalBase q‖ ^ 2 * (N:ℝ) := by
  have hw : sharpSum N (fun _ => 1) = windowWeightedSum 0 N (fun _ => 1) := by
    unfold sharpSum windowWeightedSum
    rw [show Ioc 0 N = Icc 1 N by ext x; simp only [mem_Ioc,mem_Icc]; omega]
    rfl
  have hl := centeredPole_band_lower 0 N (Nat.zero_le N) hr hr'
  rw [Nat.cast_zero, sub_zero] at hl
  simp only [pole, norm_mul, mul_pow, hw, integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self hr.le)]
  exact ⟨mul_le_mul_of_nonneg_left hl (sq_nonneg _),
    mul_le_mul_of_nonneg_left (centeredPole_band_le 0 N hr.le hr') (sq_nonneg _)⟩

theorem pole_mass : ∀ᶠ N : ℕ in atTop, ∀ q ∈ Q N,
    ‖principalBase q‖ ^ 2 * ((N:ℝ) - 1 / (2 * rad N)) ≤
      (∫ β in Set.Icc (-rad N) (rad N), ‖pole N q β‖ ^ 2) ∧
    (∫ β in Set.Icc (-rad N) (rad N), ‖pole N q β‖ ^ 2) ≤
      ‖principalBase q‖ ^ 2 * (N:ℝ) := by
  filter_upwards [rad_eventually] with N h q _
  exact band N q h.1 h.2.1

private theorem one_tail {N q a : ℕ} (hr : 0 < rad N) (hr' : rad N ≤ 1/2)
    (hq : q ∈ Q N) (ha : a ∈ openNumerators q) :
    (∫ t in Set.Ioc (0:ℝ) 1 ∩ (maj N)ᶜ, ‖pole N q (t - (a:ℝ)/q)‖ ^ 2) ≤
      ‖principalBase q‖ ^ 2 * (1 / (2 * rad N)) := by
  let c := (a:ℝ)/q
  let f : ℝ → ℝ := fun t => ‖pole N q (t - c)‖ ^ 2
  have hf : Continuous f := (((pole_continuous N q).comp
    (continuous_id.sub continuous_const)).norm.pow 2)
  have hp : Function.Periodic f 1 := by
    intro t
    simp only [f, add_sub_right_comm t 1 c, pole_periodic N q (t-c)]
  have hu : IntegrableOn f (Set.Ioc 0 1) := hf.integrableOn_Ioc
  have hsub : Set.Ioc (0:ℝ) 1 ∩ (maj N)ᶜ ⊆ Set.Ioc (0:ℝ) 1 \ centralArc N c :=
    fun _ ht => ⟨ht.1, fun h => ht.2 ⟨q,hq,a,ha,h⟩⟩
  have hsplit := integral_inter_add_sdiff (centralArc_measurable N c) hu
  rw [centralArc_integral hr' c f hp, shift_unit hp c] at hsplit
  simp only [f, add_sub_cancel_right] at hsplit
  refine (setIntegral_mono_set (hu.mono_set Set.sdiff_subset)
    (Eventually.of_forall fun t => sq_nonneg _) (ae_of_all _ (fun _ ht => hsub ht))).trans ?_
  dsimp only [f]
  linarith only [hsplit, (band N q hr hr').1,
    (band N q (by norm_num : (0:ℝ)<1/2) le_rfl).2]

theorem base_weight_sum (N : ℕ) :
    (∑ q ∈ Q N, ∑ _a ∈ openNumerators q, ‖principalBase q‖ ^ 2) =
      ∑ q ∈ (Q N).filter Squarefree, 1 / (q.totient:ℝ) := by
  rw [sum_filter]
  refine sum_congr rfl fun q hq => ?_
  by_cases hs : Squarefree q
  · have hq' := Nat.totient_pos.mpr (Q_pos hq)
    rw [ite_eq_left hs, principalBase_norm_sq hs, sum_const, nsmul_eq_mul, openNumerators_card]
    field_simp
  · rw [ite_eq_right hs, principalBase_zero hs]
    simp

theorem tails_bound (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    (∫ t in Set.Ioc (0:ℝ) 1 ∩ (maj N)ᶜ, tails N t) ≤ ε * (N:ℝ) := by
  have hlim := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/100000)).tendsto_div_nhds_zero
  filter_upwards [totient_mass_upper, rad_eventually, eventually_gt_atTop (0:ℕ),
    (hlim.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hε)]
      with N hs hr hN h
  let A := Set.Ioc (0:ℝ) 1 ∩ (maj N)ᶜ
  have hi (q a : ℕ) : IntegrableOn (fun t : ℝ => ‖pole N q (t - (a:ℝ)/q)‖ ^ 2) A :=
    (((pole_continuous N q).comp (continuous_id.sub continuous_const)).norm.pow 2
      ).integrableOn_Ioc.mono_set Set.inter_subset_left
  unfold tails
  rw [integral_finsetSum _ (fun q _ => integrable_finsetSum _ fun a _ => hi q a)]
  calc
    _ ≤ ∑ q ∈ Q N, ∑ _a ∈ openNumerators q,
        ‖principalBase q‖ ^ 2 * (1 / (2 * rad N)) := by
      refine sum_le_sum fun q hq => ?_
      rw [integral_finsetSum _ (fun a _ => hi q a)]
      exact sum_le_sum fun _ ha => one_tail hr.1 hr.2.1 hq ha
    _ ≤ 2 * Real.log N * (1 / (2 * rad N)) := by
      simp only [← sum_mul, base_weight_sum]
      exact mul_le_mul_of_nonneg_right hs (by have := hr.1; positivity)
    _ = (Real.log N / (N:ℝ)^(1/100000:ℝ)) * (N:ℝ) := by
      rw [rad]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_lt h) (Nat.cast_nonneg N)

end
end GBLin.LongArc

end

/- LongModelStep -/
section

/-! A common step length for every denominator and the resulting
mean-square estimate over each complete set of numerators. -/

namespace GBLin.LongArc

open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
open GoldbachLiLiuCanonicalPrefix
open scoped Classical

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem card_Q (N : ℕ) : (Q N).card ≤ cap N := by
  have h : Q N ⊆ Icc 1 (cap N) := filter_subset _ _
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card h

theorem model_scale : ∀ᶠ N : ℕ in atTop, 0 < N ∧ 0 < cap N ∧
    (cap N:ℝ) ^ 2 ≤ N ∧ 16 * (cap N:ℝ) * rad N ≤ 1 := by
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/20000)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ), cap_eventually,
    hlim.eventually_ge_atTop 16] with N hN hc hf
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hcap : (cap N:ℝ) ^ 2 ≤ N := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (cap_rpow N) 2).trans ?_
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
    exact (Real.rpow_le_rpow_of_exponent_le hn (show (49997/100000:ℝ)*(2:ℕ) ≤ 1 by norm_num)
      ).trans_eq (Real.rpow_one _)
  change (16:ℝ) ≤ (N:ℝ)^(1/20000:ℝ) at hf
  have h₁ := (cap_rad_mul hN).trans (one_div_le_one_div_of_le (by norm_num) hf)
  have h₂ : (cap N:ℝ) ≤ (cap N:ℝ)^2 := le_self_pow₀ (by exact_mod_cast hc) (by decide)
  exact ⟨hN,hc,hcap,by linarith [mul_le_mul_of_nonneg_left h₂ (rad_pos hN).le]⟩

private theorem step_length {N : ℕ} (hN : 0 < N) (hc : 0 < cap N)
    (hsmall : 16 * (cap N:ℝ) * rad N ≤ 1) :
    ∃ J : ℕ, 0 < J ∧ cap N * J ≤ N ∧
      (cap N:ℝ) * rad N ≤ 1/(16*(J:ℝ)) ∧
      1/(J:ℝ) ≤ 32 * (cap N:ℝ) * rad N := by
  let y := 1 / (16 * (cap N:ℝ) * rad N)
  let J := ⌊y⌋₊
  have hr := rad_pos hN
  have hy : 1 ≤ y := (le_div_iff₀ (by positivity)).mpr (by simpa only [one_mul])
  have hJ : 1 ≤ J := Nat.le_floor (by simpa only [Nat.cast_one] using hy)
  have hj : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hJp : (0:ℝ) < J := by positivity
  have hJ' : (J:ℝ) ≤ y := Nat.floor_le (zero_le_one.trans hy)
  have hJ'' : y ≤ 2 * (J:ℝ) := by linarith only [hj, Nat.lt_floor_add_one y]
  have hy' := (le_div_iff₀ (by positivity)).mp hJ'
  refine ⟨J,hJ,?_,?_,?_⟩
  · have hle : (cap N:ℝ) * (J:ℝ) ≤ 1 / rad N := by
      rw [le_div_iff₀ hr]
      linarith only [hy', show 0 ≤ (cap N:ℝ) * J * rad N from by positivity]
    have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
    have hnr : 1 / rad N ≤ (N:ℝ) := by
      rw [rad, div_div_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hN' (by norm_num))
    exact_mod_cast hle.trans hnr
  · rw [le_div_iff₀ (by positivity)]
    linarith only [hy']
  · rw [div_le_iff₀ hJp]
    linarith only [(div_le_iff₀ (by positivity)).mp hJ'']

private theorem near_integral {N q : ℕ} (hq : q ∈ Q N)
    (t : ℝ) (ht : t ∈ denArc N q) :
    ‖(((q:ℝ)*t:ℝ) : AddCircle (1:ℝ))‖ ≤ (cap N:ℝ)*rad N := by
  obtain ⟨a,_,ha⟩ := mem_denArc.mp ht
  change ‖((t - (a:ℝ)/q : ℝ) : AddCircle (1:ℝ))‖ ≤ rad N at ha
  have h := Q_pos hq
  have he : (q:ℝ)*t = q • (t - (a:ℝ)/q) + a • (1:ℝ) := by
    rw [nsmul_eq_mul, nsmul_eq_mul]
    field_simp
    ring
  rw [he, AddCircle.coe_add, AddCircle.coe_nsmul, AddCircle.coe_nsmul,
    AddCircle.coe_period, smul_zero, add_zero]
  exact norm_nsmul_le.trans (mul_le_mul (by exact_mod_cast Q_le hq) ha
    (norm_nonneg _) (Nat.cast_nonneg _))

theorem step_all :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop,
      (∑ q ∈ Q N, ∑ a ∈ openNumerators q,
        ∫ β in Set.Icc (-rad N) (rad N), ‖E N q (β + (a:ℝ)/q)‖ ^ 2)
      ≤ B * (N:ℝ) * logScale N ^ 5 * (rad N * (cap N:ℝ)^2) := by
  obtain ⟨C,hC,hstep⟩ := step_bound
  refine ⟨32*C,by positivity,?_⟩
  filter_upwards [model_scale, rad_eventually] with N hs hr
  obtain ⟨J,hJ,hJc,hJr,hJs⟩ := step_length hs.1 hs.2.1 hs.2.2.2
  have hn := hs.1
  have hl : 0 ≤ logScale N := zero_le_one.trans (one_le_logScale hn)
  have hrp := hr.1
  calc
    _ ≤ ∑ _q ∈ Q N, C * (N:ℝ) * logScale N ^ 5 / J := by
      apply sum_le_sum
      intro q hq
      have hc : Continuous (fun t => ‖E N q t‖ ^ 2) :=
        (continuous_sharpSum _ _).norm.pow 2
      have hp : Function.Periodic (fun t => ‖E N q t‖ ^ 2) 1 := by
        intro t
        simp only [E, sharp_periodic N (errorCoeff q) t]
      rw [← denArc_integral hr.2.1 hr.2.2 hq _ hc hp]
      exact hstep N q J (Q_pos hq) hJ ((Nat.mul_le_mul_right J (Q_le hq)).trans hJc) _
        (measurableSet_Ioc.inter (denArc_measurable N q)) Set.inter_subset_left
        fun t ht => (near_integral hq t ht.2).trans hJr
    _ ≤ (cap N:ℝ) * (C * (N:ℝ) * logScale N ^ 5 * (32 * (cap N:ℝ) * rad N)) := by
      rw [sum_const, nsmul_eq_mul, div_eq_mul_one_div]
      exact mul_le_mul (by exact_mod_cast card_Q N) (mul_le_mul_of_nonneg_left hJs
        (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

end
end GBLin.LongArc

end

/- LongModel -/
section

/-! Replacing the clipped sum by the central pole on every major arc.
First compare to the full von Mangoldt sum, then to the progression
model, and finally use its local principal-mode approximation. -/

namespace GBLin.LongArc
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
open GoldbachLiLiuCanonicalPrefix
open scoped Classical

noncomputable section

private def diff (N q a : ℕ) (β : ℝ) : ℂ :=
  sharpSum N (model q) (β + (a:ℝ)/q) - pole N q β

private theorem diff_cont (N q a : ℕ) : Continuous (diff N q a) :=
  ((continuous_sharpSum N (model q)).comp
    (continuous_id.add continuous_const)).sub (pole_continuous N q)

private theorem diff_all : ∀ᶠ N : ℕ in atTop,
    (∑ q ∈ Q N, ∑ a ∈ openNumerators q,
      ∫ β in Set.Icc (-rad N) (rad N), ‖diff N q a β‖ ^ 2)
    ≤ 128 * (N:ℝ) * logScale N ^ 5 * (rad N * (cap N:ℝ)^2) := by
  filter_upwards [model_scale] with N hs
  obtain ⟨hn,_,hc,hr⟩ := hs
  have hrp := rad_pos hn
  have hL := one_le_pow₀ (one_le_logScale hn) (n := 5)
  have hu {q : ℕ} (hq : q ∈ Q N) : rad N ≤ 1 / (2 * (q:ℝ)) := by
    have hqp := Q_pos hq
    have hle : (q:ℝ) ≤ cap N := by exact_mod_cast Q_le hq
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hle hrp.le, mul_nonneg (Nat.cast_nonneg q (α := ℝ)) hrp.le]
  calc
    _ ≤ ∑ _q ∈ Q N, (cap N:ℝ) * (2 * rad N * (64 * (N:ℝ))) := by
      refine sum_le_sum fun q hq => ?_
      calc
        _ ≤ ∑ _a ∈ openNumerators q, ∫ _β in Set.Icc (-rad N) (rad N), 64 * (N:ℝ) := by
          refine sum_le_sum fun a ha => ?_
          apply setIntegral_mono_on ((diff_cont N q a).norm.pow 2).integrableOn_Icc
            continuous_const.integrableOn_Icc measurableSet_Icc
          intro β hβ
          have hm := Arc.model_close N q (a:ℤ) (Q_pos hq) (mem_filter.mp ha).2 β
            ((abs_le.mpr hβ).trans (hu hq))
          rw [Int.cast_natCast, add_comm] at hm
          refine (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans ?_
          rw [mul_pow]
          have hcap : (q:ℝ)^2 ≤ N := (pow_le_pow_left₀ (Nat.cast_nonneg _)
            (by exact_mod_cast Q_le hq) 2).trans hc
          linarith
        _ ≤ _ := by
          rw [setIntegral_const, Real.volume_real_Icc, sub_neg_eq_add, ← two_mul,
            max_eq_left (by positivity), smul_eq_mul, sum_const, nsmul_eq_mul, openNumerators_card]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Nat.totient_le q).trans (Q_le hq)) (by positivity)
    _ ≤ (cap N:ℝ) * ((cap N:ℝ) * (2 * rad N * (64 * (N:ℝ)))) * logScale N ^ 5 := by
      rw [sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (show ((Q N).card:ℝ) ≤ cap N from
        by exact_mod_cast card_Q N) (by positivity)).trans
          (le_mul_of_one_le_right (by positivity) hL)
    _ = _ := by ring

private theorem cut_all (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    (∑ q ∈ Q N, ∑ a ∈ openNumerators q,
      ∫ β in Set.Icc (-rad N) (rad N),
        ‖S N (β+(a:ℝ)/q) - SΛ N (β+(a:ℝ)/q)‖ ^ 2)
    ≤ ε * (N:ℝ) / (Real.log (N:ℝ)) ^ 4 := by
  filter_upwards [cut_energy ε hε,maj_integral] with N hh h
  have hc : Continuous (fun t => ‖S N t - SΛ N t‖ ^ 2) :=
    ((S_continuous N).sub (continuous_sharpSum _ _)).norm.pow 2
  have hp : Function.Periodic (fun t => ‖S N t - SΛ N t‖ ^ 2) 1 := by
    intro t
    simp only [S_periodic N t, SΛ, sharp_periodic N ArithmeticFunction.vonMangoldt t]
  rw [← h _ hc hp]
  exact le_trans (setIntegral_mono_set hc.integrableOn_Ioc (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun _ hx => hx.1)) hh

private theorem norm_three (u v w : ℂ) :
    ‖u+v+w‖ ^ 2 ≤ 3 * ‖u‖ ^ 2 + 3 * ‖v‖ ^ 2 + 3 * ‖w‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
    (add_le_add_left (norm_add_le _ _) ‖w‖)) 2).trans ?_
  linarith [sq_nonneg (‖u‖-‖v‖),sq_nonneg (‖v‖-‖w‖),sq_nonneg (‖w‖-‖u‖)]

private theorem E_sub (N q : ℕ) (t : ℝ) :
    E N q t = SΛ N t - sharpSum N (model q) t := by
  simp only [E,SΛ,sharpSum,errorCoeff,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

private theorem single (N q a : ℕ) :
    (∫ β in Set.Icc (-rad N) (rad N), ‖S N (β + (a:ℝ)/q) - pole N q β‖ ^ 2)
    ≤ 3 * (∫ β in Set.Icc (-rad N) (rad N),
      ‖S N (β+(a:ℝ)/q) - SΛ N (β+(a:ℝ)/q)‖ ^ 2)
      + 3 * (∫ β in Set.Icc (-rad N) (rad N), ‖E N q (β + (a:ℝ)/q)‖ ^ 2)
      + 3 * (∫ β in Set.Icc (-rad N) (rad N), ‖diff N q a β‖ ^ 2) := by
  let c := (a:ℝ)/q
  have ht : Continuous (fun β => β+c) := continuous_id.add continuous_const
  have hi : IntegrableOn (fun β => 3 * ‖S N (β+c) - SΛ N (β+c)‖ ^ 2)
      (Set.Icc (-rad N) (rad N)) :=
    (continuous_const.mul ((((S_continuous N).sub (continuous_sharpSum _ _)).comp ht
      ).norm.pow 2)).integrableOn_Icc
  have hj : IntegrableOn (fun β => 3 * ‖E N q (β+c)‖ ^ 2) (Set.Icc (-rad N) (rad N)) :=
    (continuous_const.mul (((continuous_sharpSum _ _).comp ht).norm.pow 2)).integrableOn_Icc
  have hk : IntegrableOn (fun β => 3 * ‖diff N q a β‖ ^ 2) (Set.Icc (-rad N) (rad N)) :=
    (continuous_const.mul ((diff_cont N q a).norm.pow 2)).integrableOn_Icc
  simp only [← integral_const_mul]
  erw [← integral_add hi hj, ← integral_add (hi.add hj) hk]
  simp only [Pi.add_apply]
  refine setIntegral_mono_on ((((S_continuous N).comp ht).sub
    (pole_continuous N q)).norm.pow 2).integrableOn_Icc ((hi.add hj).add hk)
    measurableSet_Icc ?_
  intro β _
  have h := norm_three (S N (β+c) - SΛ N (β+c)) (E N q (β+c)) (diff N q a β)
  rw [E_sub, diff, sub_add_sub_cancel, sub_add_sub_cancel] at h
  rw [E_sub]
  exact h

private theorem log_budget {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      C * (N:ℝ) * logScale N ^ 5 * (rad N * (cap N:ℝ)^2) ≤
        ε * (N:ℝ) / (Real.log (N:ℝ)) ^ 4 := by
  have hlim := (isLittleO_log_rpow_rpow_atTop (9:ℝ)
    (by norm_num : (0:ℝ)<1/20000)).tendsto_div_nhds_zero
  have hh : 0 < ε / (C * 4^5) := by positivity
  filter_upwards [eventually_gt_atTop (0:ℕ), (hlim.comp tendsto_natCast_atTop_atTop
    ).eventually (gt_mem_nhds hh),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
      with N hN h hl
  change (Real.log (N:ℝ)) ^ (9:ℝ) / (N:ℝ)^(1/20000:ℝ) < _ at h
  rw [show (9:ℝ) = ((9:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h
  change 1 ≤ Real.log (N:ℝ) at hl
  have hp : 0 < Real.log (N:ℝ) := zero_lt_one.trans_le hl
  have hsc : logScale N ≤ 4 * Real.log (N:ℝ) := by
    rw [logScale, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    linarith only [Real.log_two_lt_d9,hl]
  have hsl : 0 ≤ logScale N := zero_le_one.trans (one_le_logScale hN)
  calc
    _ ≤ C * (N:ℝ) * (4 * Real.log N)^5 * (1 / (N:ℝ)^(1/20000:ℝ)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsl hsc 5)
        (by positivity)) (cap_rad_mul hN) (by have := rad_pos hN; positivity) (by positivity)
    _ = ((Real.log N)^9 / (N:ℝ)^(1/20000:ℝ)) * (C * 4^5) * (N:ℝ) / (Real.log N)^4 := by
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (by positivity)).mp h.le) (by positivity)) (by positivity)

theorem model_energy (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    (∑ q ∈ Q N, ∑ a ∈ openNumerators q,
      ∫ β in Set.Icc (-rad N) (rad N), ‖S N (β + (a:ℝ)/q) - pole N q β‖ ^ 2)
    ≤ ε * (N:ℝ) / (Real.log (N:ℝ)) ^ 4 := by
  obtain ⟨B,hB,hstep⟩ := step_all
  filter_upwards [cut_all (ε/6) (by positivity), hstep, diff_all,
    log_budget (C := 3*B+384) (ε := ε/2) (by positivity) (by positivity)]
      with N hc hs hd hl
  have h := sum_le_sum (s := Q N) (fun q _ =>
    sum_le_sum (s := openNumerators q) fun a _ => single N q a)
  simp only [sum_add_distrib, ← mul_sum] at h
  refine h.trans ?_
  have hh := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ 3 by norm_num))
    (mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ 3 by norm_num)))
    (mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ 3 by norm_num))
  refine hh.trans ?_
  linear_combination hl

end
end GBLin.LongArc

end

/- LongMajorScale -/
section

/-!
Uniform variation of a fixed mixed moment on the major arcs.
The elementary phase estimate follows the argument for e_difference in
BlueLinnikShortLargeValueEnergy.lean.  The moment and Fourier conventions
are those of GoldbachLiLiuMixedResidual and GoldbachLiLiuFourier.
-/

namespace GBLin.LongArc
open Filter Finset MeasureTheory GoldbachLiLiuMixedResidual GoldbachLiLiuFourier
open scoped ComplexConjugate

private theorem major_phase_dist (s t : ℝ) :
    ‖phase s - phase t‖ ≤ 8 * |s - t| := by
  have he : phase s = phase (s-t) * phase t := by
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = ‖(phase (s-t)-1)*phase t‖ := by rw [he]; congr 1; ring
    _ = ‖phase (s-t)-1‖ := by
      rw [norm_mul, show ‖phase t‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]
    _ ≤ |2 * Real.pi * (s-t)| := by
      unfold phase
      rw [mul_comm _ Complex.I]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

theorem major_Z_dist {L : ℕ} (hL : 0 < L) (s t : ℝ) :
    ‖Z L s - Z L t‖ ≤ 8 * (2 : ℝ)^L * |s - t| := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  unfold Z dyadic
  rw [← sub_div, norm_div, Complex.norm_natCast, div_le_iff₀ hL', ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin L, 8 * (2 : ℝ)^L * |s-t| := by
      apply sum_le_sum
      intro k _
      refine (major_phase_dist _ _).trans ?_
      push_cast
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^(k.val+1)),
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) k.isLt) (by norm_num))
        (abs_nonneg _)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

private theorem major_pow_dist {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (i : ℕ) :
    ‖z^i - w^i‖ ≤ (i : ℝ) * ‖z - w‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_succ, show z^i*z - w^i*w = (z^i - w^i)*z + w^i*(z-w) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hz).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw))

private theorem major_moment_dist {i j : ℕ} (hi : i ≤ 3) (hj : j ≤ 3)
    {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |moment i j z - moment i j w| ≤ 6 * ‖z - w‖ := by
  unfold moment
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [show z^i * (conj z)^j - w^i * (conj w)^j =
      (z^i - w^i) * (conj z)^j + w^i * ((conj z)^j - (conj w)^j) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, ← map_pow, ← map_pow, ← map_sub,
    Complex.norm_conj, Complex.norm_conj, norm_pow, norm_pow]
  calc
    _ ≤ (i : ℝ) * ‖z-w‖ + (j : ℝ) * ‖z-w‖ := by
      exact add_le_add
        ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans
          (major_pow_dist hz hw i))
        ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)).trans
          (major_pow_dist hz hw j))
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i+j ≤ 6 by omega))
        (norm_nonneg _)

private theorem major_length_scale {N L : ℕ} (hN : 2 ≤ N) (h : Range N L) :
    0 < L ∧ (2 : ℝ)^L ≤ (N : ℝ) ^ (9999 / 10000 : ℝ) := by
  have hl : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)
  obtain ⟨h1,h2⟩ := h
  refine ⟨by omega, ?_⟩
  have hlog : (2 : ℝ)^Nat.log 2 N ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  calc
    _ ≤ ((2 : ℝ)^Nat.log 2 N) ^ (9999 / 10000 : ℝ) := by
      rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have ht : (10000 : ℝ)*L ≤ 9999*(Nat.log 2 N : ℝ) := by exact_mod_cast h2
      linarith
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hlog (by norm_num)

theorem major_scale {i j : ℕ} (hi : i ≤ 3) (hj : j ≤ 3) :
    ∀ᶠ N : ℕ in atTop,
      1 / (2 * rad N) ≤ ((Real.log N)^2)⁻¹ * (N : ℝ) ∧
      ∀ L, Range N L → 0 < L ∧ ∀ t : ℝ, ∀ β ∈ Set.Icc (-rad N) (rad N),
        |moment i j (Z L (β+t)) - moment i j (Z L t)| ≤ ((Real.log N)^2)⁻¹ := by
  have ht := ((isLittleO_log_rpow_rpow_atTop 2
    (show (0 : ℝ) < 1/100000 by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (show (0 : ℝ) < 1/48 by norm_num)
  filter_upwards [eventually_ge_atTop 2, ht] with N hN hn
  have hn1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hnp : 0 < (N : ℝ) := by linarith
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos hn1
  have h : 48 * Real.log (N : ℝ)^2 ≤ (N : ℝ)^(1 / 100000 : ℝ) := by
    simp only [Function.comp_apply, Real.rpow_two, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (Real.log (N : ℝ))), abs_of_pos (by positivity :
        0 < (N : ℝ) ^ (1 / 100000 : ℝ))] at hn
    linarith
  constructor
  · unfold rad
    have hp : 0 < (N : ℝ)^(1/100000 : ℝ) := by positivity
    rw [inv_mul_eq_div]
    field_simp
    linarith [sq_nonneg (Real.log (N : ℝ))]
  intro L hL
  obtain ⟨hpos,hpow⟩ := major_length_scale hN hL
  refine ⟨hpos, fun t β hβ => ?_⟩
  refine (major_moment_dist hi hj (Z_norm_le hpos _) (Z_norm_le hpos _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (major_Z_dist hpos _ _) (by norm_num : (0:ℝ) ≤ 6)).trans ?_
  rw [add_sub_cancel_right]
  have hβ' : |β| ≤ (N : ℝ)^(1 / 100000 : ℝ) / N := abs_le.mpr hβ
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hβ' (show 0 ≤ 8 * (2 : ℝ)^L by positivity)) (by norm_num)).trans ?_
  rw [← one_div, le_div_iff₀ (by positivity)]
  field_simp
  calc
    _ = 48 * (Real.log (N : ℝ))^2 * (2 : ℝ)^L * (N : ℝ)^(1/100000:ℝ) := by ring
    _ ≤ (N : ℝ)^(1/100000 : ℝ) * (N : ℝ)^(9999/10000:ℝ) * (N : ℝ)^(1/100000:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul h hpow (by positivity) (by positivity)) (by positivity)
    _ ≤ (N : ℝ) := by
      rw [← Real.rpow_add hnp, ← Real.rpow_add hnp]
      exact (Real.rpow_le_rpow_of_exponent_le hn1.le (by norm_num : (1:ℝ)/100000 + 9999/10000 + 1/100000 ≤ 1)).trans_eq (Real.rpow_one _)

end GBLin.LongArc

end

/- LongMajorCompare -/
section

/-!
The mixed-moment comparison is centered at the model pole, using the
weighted square estimate of GoldbachLiLiuApproximation.  The common
error coefficient is the inverse square of the natural logarithm.
-/

namespace GBLin.LongArc

open scoped Classical
open Filter Finset MeasureTheory GoldbachLiLiuCanonicalPrefix GoldbachLiLiuMixedResidual

private theorem major_point {p s : ℂ} {l d e : ℝ} (hl : 0 < l) (hd : |d| ≤ 1)
    (hde : |d-e| ≤ l) :
    |‖s‖^2 * d - ‖p‖^2 * e| ≤ (1+l⁻¹) * ‖s-p‖^2 + (2*l)*‖p‖^2 := by
  have h₁ := GoldbachLiLiuApproximation.weighted_square_error
    (S := p) (E := p-s) hl zero_le_one hd
  have h₂ := GoldbachLiLiuApproximation.weighted_square_error
    (S := p) (E := p-s) (D := -d) hl zero_le_one (by rwa [abs_neg])
  rw [sub_sub_cancel, norm_sub_rev p s] at h₁ h₂
  have hh := abs_le.mp hde
  have hm := mul_le_mul_of_nonneg_left hh.1 (sq_nonneg ‖p‖)
  have hp := mul_le_mul_of_nonneg_left hh.2 (sq_nonneg ‖p‖)
  exact abs_le.mpr ⟨by linarith only [h₁, hm], by linarith only [h₂, hp]⟩

private theorem major_arc {s p : ℝ → ℂ} {f : ℝ → ℝ} {e h l b n : ℝ}
    (hs : Continuous s) (hp : Continuous p) (hf : Continuous f)
    (he : |e| ≤ 1) (hl : 0 < l)
    (hc : ∀ β ∈ Set.Icc (-h) h, |f β| ≤ 1 ∧ |f β - e| ≤ l)
    (hm : b * (n - l*n) ≤ (∫ β in Set.Icc (-h) h, ‖p β‖^2) ∧
      (∫ β in Set.Icc (-h) h, ‖p β‖^2) ≤ b*n) :
    |(∫ β in Set.Icc (-h) h, ‖s β‖^2 * f β) - b*n*e| ≤
      (1+l⁻¹) * (∫ β in Set.Icc (-h) h, ‖s β - p β‖^2) + (3*l*n)*b := by
  let I := Set.Icc (-h) h
  have hPt : IntegrableOn (fun β => ‖p β‖^2) I volume :=
    (hp.norm.pow 2).integrableOn_Icc
  have hSt : IntegrableOn (fun β => ‖s β‖^2 * f β) I volume :=
    ((hs.norm.pow 2).mul hf).integrableOn_Icc
  have hEt : IntegrableOn (fun β => ‖s β - p β‖^2) I volume :=
    ((hs.sub hp).norm.pow 2).integrableOn_Icc
  have hPte := hPt.mul_const e
  have hmain :
      |(∫ β in I, ‖s β‖^2 * f β) - (∫ β in I, ‖p β‖^2) * e| ≤
        (1+l⁻¹) * (∫ β in I, ‖s β - p β‖^2) + (2*l) * (∫ β in I, ‖p β‖^2) := by
    rw [← integral_mul_const, ← integral_sub hSt hPte, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hEt.const_mul _) (hPt.const_mul _)]
    refine abs_integral_le_integral_abs.trans
      (setIntegral_mono_on (hSt.sub hPte).abs ((hEt.const_mul _).add (hPt.const_mul _))
        measurableSet_Icc ?_)
    intro β hβ
    exact major_point hl (hc β hβ).1 (hc β hβ).2
  have hrem : |(∫ β in I, ‖p β‖^2) * e - b*n*e| ≤ b*(l*n) := by
    rw [← sub_mul, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) he).trans ?_
    rw [abs_of_nonpos (sub_nonpos.mpr hm.2)]
    linarith only [hm.1]
  refine (abs_sub_le _ ((∫ β in I, ‖p β‖^2) * e) _).trans ?_
  have hh := mul_le_mul_of_nonneg_left hm.2 (by positivity : 0 ≤ 2*l)
  dsimp only [I] at hmain hrem ⊢
  linarith only [hmain, hrem, hh]

private theorem major_sum_discrete (N L i j : ℕ) :
    (∑ q ∈ Q N, ∑ a ∈ openNumerators q, ‖principalBase q‖^2 * (N : ℝ) *
      moment i j (Z L ((a : ℝ)/q))) = (2 * (N : ℝ)) * discrete N L i j := by
  unfold discrete
  rw [← mul_assoc, show 2 * (N:ℝ) * (1/2) = N by ring, sum_filter, mul_sum]
  apply sum_congr rfl
  intro q _
  by_cases hq : Squarefree q
  · rw [ite_eq_left hq, principalBase_norm_sq hq, mul_sum]
    apply sum_congr rfl
    intro a _
    ring
  · simp [hq, principalBase_zero hq]

private theorem major_numerical {l n ε : ℝ} (hn : 0 < n) (hl : 1 ≤ l)
    (he : 4 ≤ ε*l) :
    (1 + ((l^2)⁻¹)⁻¹) * (n / l^4) + 3 * (l^2)⁻¹ * n * (2*l) ≤ ε*(2*n) := by
  have hp : 0 < l := by linarith
  rw [inv_inv]
  have h1 : (1+l^2)*(n/l^4) ≤ 2*n/l := by
    have hc : 1+l^2 ≤ 2*l^3 := by
      have ht := pow_le_pow_right₀ hl (show 2 ≤ 3 by decide)
      have hv := one_le_pow₀ hl (n:=3)
      linarith
    rw [← mul_div_assoc]
    field_simp
    nlinarith only [hc, mul_le_mul_of_nonneg_right hc hn.le]
  have h2 : 3*(l^2)⁻¹*n*(2*l) = 6*n/l := by field_simp; ring
  rw [h2]
  refine (add_le_add_left h1 _).trans ?_
  rw [← add_div, div_le_iff₀ hp]
  nlinarith only [mul_le_mul_of_nonneg_right he hn.le]

private theorem major_sum_le {N : ℕ} {A B E : ℕ → ℕ → ℝ} {l : ℝ}
    (h : ∀ q ∈ Q N, ∀ a ∈ openNumerators q,
      |A q a - B q a| ≤ (1+l⁻¹) * E q a + (3*l*N) * ‖principalBase q‖^2) :
    |(∑ q ∈ Q N, ∑ a ∈ openNumerators q, A q a) -
      ∑ q ∈ Q N, ∑ a ∈ openNumerators q, B q a| ≤
      (1+l⁻¹) * (∑ q ∈ Q N, ∑ a ∈ openNumerators q, E q a) +
      (3*l*N) * ∑ q ∈ (Q N).filter Squarefree, 1 / (q.totient : ℝ) := by
  rw [← sum_sub_distrib, ← base_weight_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro q hq
  rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (h q hq))

theorem major_of_model {N L i j : ℕ} {ε : ℝ}
    (hn : 0 < (N:ℝ)) (hl : 1 ≤ Real.log (N:ℝ)) (he : 4 ≤ ε*Real.log (N:ℝ))
    (hL : 0 < L)
    (hr : 1 / (2 * rad N) ≤ ((Real.log N)^2)⁻¹ * (N : ℝ))
    (hmom : ∀ t : ℝ, ∀ β ∈ Set.Icc (-rad N) (rad N),
        |moment i j (Z L (β+t)) - moment i j (Z L t)| ≤ ((Real.log N)^2)⁻¹)
    (hgeo : ∀ (f : ℝ → ℝ), Continuous f → Function.Periodic f 1 →
        (∫ t in Set.Ioc (0:ℝ) 1 ∩ maj N, f t) =
          ∑ q ∈ Q N, ∑ a ∈ openNumerators q,
            ∫ β in Set.Icc (-rad N) (rad N), f (β + (a:ℝ)/q))
    (hmass : ∀ q ∈ Q N,
      ‖principalBase q‖ ^ 2 * ((N:ℝ) - 1 / (2 * rad N)) ≤
        (∫ β in Set.Icc (-rad N) (rad N), ‖pole N q β‖ ^ 2) ∧
      (∫ β in Set.Icc (-rad N) (rad N), ‖pole N q β‖ ^ 2) ≤
        ‖principalBase q‖ ^ 2 * (N:ℝ))
    (hmodel : (∑ q ∈ Q N, ∑ a ∈ openNumerators q,
        ∫ β in Set.Icc (-rad N) (rad N), ‖S N (β + (a:ℝ)/q) - pole N q β‖ ^ 2)
      ≤ (N:ℝ) / (Real.log (N:ℝ)) ^ 4)
    (hφ : (∑ q ∈ (Q N).filter Squarefree, 1 / (q.totient:ℝ)) ≤ 2 * Real.log N) :
    |int N L (maj N) (moment i j) - discrete N L i j| ≤ ε := by
  let l := ((Real.log N)^2)⁻¹
  have hp : 0 < Real.log N := by linarith
  have hlp : 0 < l := by unfold l; positivity
  have hmc : Continuous (moment i j) := by unfold moment; fun_prop
  have hper : Function.Periodic (fun t => ‖S N t‖^2 * moment i j (Z L t)) 1 := by
    intro t
    simp only [S_periodic N t, Z_periodic L t]
  have hh := hgeo (fun t => ‖S N t‖^2 * moment i j (Z L t))
    (((S_continuous N).norm.pow 2).mul (hmc.comp (Z_continuous L))) hper
  unfold int
  rw [hh, div_sub' (by positivity : 2*(N:ℝ) ≠ 0), abs_div,
    abs_of_pos (by positivity : 0 < 2*(N:ℝ)), div_le_iff₀ (by positivity), ← major_sum_discrete]
  refine (major_sum_le (l := l) (E := fun q a =>
    ∫ β in Set.Icc (-rad N) (rad N), ‖S N (β + (a:ℝ)/q) - pole N q β‖ ^ 2) ?_).trans ?_
  · intro q hq a _
    have hx : Continuous (fun β : ℝ => β + (a:ℝ)/q) := continuous_id.add continuous_const
    exact major_arc ((S_continuous N).comp hx) (pole_continuous N q)
      (hmc.comp ((Z_continuous L).comp hx))
      (abs_moment_le_one i j (Z_norm_le hL _)) hlp
      (fun β hβ => ⟨abs_moment_le_one i j (Z_norm_le hL _), hmom _ β hβ⟩)
      ⟨(mul_le_mul_of_nonneg_left (sub_le_sub_left hr _) (sq_nonneg _)).trans (hmass q hq).1,
        (hmass q hq).2⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left hmodel (by positivity))
    (mul_le_mul_of_nonneg_left hφ (by positivity))).trans (major_numerical hn hl he)

end GBLin.LongArc

end

/- LongMajor -/
section

/-! Uniform replacement of the moments on the long major arcs by the discrete model. -/

namespace GBLin.LongArc

open Filter GoldbachLiLiuMixedResidual

theorem major (i j : ℕ) (hi : i ≤ 3) (hj : j ≤ 3) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ L, Range N L →
      |int N L (maj N) (moment i j) - discrete N L i j| ≤ ε := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hlog.eventually_ge_atTop 1,
    hlog.eventually_ge_atTop (4 / ε), major_scale hi hj, maj_integral, pole_mass,
    model_energy 1 zero_lt_one, totient_mass_upper] with N hn hl he hs hgeo hmass hm hφ
  intro L hL
  obtain ⟨hp, hd⟩ := hs.2 L hL
  rw [one_mul] at hm
  have he' : 4 ≤ ε * Real.log (N : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp he
  exact major_of_model (by exact_mod_cast hn) hl he' hp hs.1 hd hgeo hmass hm hφ

end GBLin.LongArc

end

/- LongPSDFull -/
section

/-!
Two unrestricted second moments. We use the prime-pair estimates
from Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8, with the real-square
variant from LinnikTripleCenteredEnergy.lean.
-/

namespace GBLin.LongArc

open Filter Finset MeasureTheory GoldbachLiLiuFourier GoldbachLiLiuEvenLength
open GoldbachLiLiuMixedResidual GoldbachLiLiuWeightedCongruence
open GoldbachLinnikTriple (K20 natLog_real_bounds full_reSq_energy_le_of_average_eight008)
open scoped Classical Topology

theorem moment20 (z : ℂ) : moment 2 0 z = (z ^ 2).re := by
  simp only [moment, pow_zero, mul_one]

theorem moment33 (z : ℂ) : moment 3 3 z = ‖z‖ ^ 6 := by
  rw [moment, ← mul_pow, Complex.mul_conj', ← pow_mul, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem int11 (N L : ℕ) (A : Set ℝ) : int N L A (moment 1 1) =
    (∫ t in Set.Ioc (0:ℝ) 1 ∩ A, ‖S N t‖^2 * ‖Z L t‖^2)/(2*(N:ℝ)) := by
  simp_rw [int, norm_sq_eq_moment (Z L _)]

theorem int20 (N L : ℕ) (A : Set ℝ) : int N L A (moment 2 0) =
    (∫ t in Set.Ioc (0:ℝ) 1 ∩ A, ‖S N t‖^2 * ((Z L t)^2).re)/(2*(N:ℝ)) := by
  simp_rw [int, moment20]

theorem int33 (N L : ℕ) (A : Set ℝ) : int N L A (moment 3 3) =
    (∫ t in Set.Ioc (0:ℝ) 1 ∩ A, ‖S N t‖^2 * ‖Z L t‖^6)/(2*(N:ℝ)) := by
  simp_rw [int, moment33]

private theorem full_diagonal :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, 0 < L →
      primeDifferenceWeight N (cut N) 0 / (2 * (N:ℝ) * L) ≤
        (17331/50000:ℝ) * (9999/10000) * ((Nat.log 2 N:ℝ)+1) / L := by
  filter_upwards [full_diagonal_tight_eventual, exponentCount_tendsto.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with N hd he hN
  intro L hL
  have hE : (0:ℝ) < exponentCount N := by positivity
  have hH := (exponentCount_bounds hN).2
  have hB := (natLog_real_bounds hN).1
  have hE' : (exponentCount N:ℝ) ≤ (9999/10000) * ((Nat.log 2 N:ℝ)+1) := by
    linarith
  calc
    _ = primeDifferenceWeight N (cut N) 0 / (2*(N:ℝ)*exponentCount N)
        * (exponentCount N:ℝ) / L := by field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [mul_assoc (17331/50000:ℝ)]
      exact mul_le_mul (hd _) hE' hE.le (by positivity)

theorem full11 (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, Range N L →
      int N L Set.univ (moment 1 1) ≤
        1001/250 * binaryGramLimit +
          (17331/50000:ℝ) * (9999/10000) * ((Nat.log 2 N:ℝ)+1) / L + ε := by
  have ht := binaryGram_tendsto.eventually_lt_const
    (show binaryGramLimit < binaryGramLimit + ε/5 by linarith)
  filter_upwards [eventual_primeDifferenceWeight_le_for_cutoff_eight008, full_diagonal,
    range_eventually ht, eventually_gt_atTop (0:ℕ),
    range_eventually (eventually_gt_atTop 0)] with N hp hd hN hn hL
  intro L hr
  rw [int11, Set.inter_univ]
  have hl := hL L hr
  refine (full_binary_energy_le_of_average_eight008 hn hl (hp (cut N) le_rfl)).trans ?_
  linarith only [hd L hl, hN L hr, hε]

theorem full20 (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, Range N L →
      int N L Set.univ (moment 2 0) ≤ 1001/250 * K20 + ε := by
  have ht := (gram_tendsto 1 0 (by decide) (by decide)).eventually_lt_const
    (show gram (1+1) 0 < K20 + ε/5 from
      (show K20 < K20 + ε/5 by linarith))
  filter_upwards [eventual_primeDifferenceWeight_le_for_cutoff_eight008,
    range_eventually ht, eventually_gt_atTop (0:ℕ),
    range_eventually (eventually_gt_atTop 0)] with N hp hN hn hL
  intro L hr
  rw [int20, Set.inter_univ]
  refine (full_reSq_energy_le_of_average_eight008 hn (hL L hr) (hp (cut N) le_rfl)).trans ?_
  have hx : Binary13.Products.dO * averageOn L 2 0 (Iic (4*2^L)) < K20 + ε/5 := hN L hr
  linarith only [hx, hε]

end GBLin.LongArc

end

/- LongPSDResidual -/
section

/-! Remove the small contraction used for the grid, then split the residual
into its major-arc, good minor-arc and exceptional minor-arc integrals. -/

namespace GBLin.LongArc
open Filter MeasureTheory GoldbachLiLiuMixedResidual LongPSD

private theorem contracted {L : ℕ} (hL : 1 ≤ L) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    tripleRes z ≤ tripleRes ((shrink L : ℂ) * z) + 6 / (L:ℝ)^2 := by
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hu : (1:ℝ) / (L:ℝ)^2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hs : 0 ≤ shrink L := sub_nonneg.mpr hu
  have ht : shrink L ≤ 1 := sub_le_self _ (by positivity)
  have hs2 := pow_le_one₀ (n := 2) hs ht
  have hs6 := pow_le_one₀ (n := 6) hs ht
  have hsmall : 1 - shrink L ^ 6 ≤ 6 / (L:ℝ)^2 := by
    have hk := one_add_mul_le_pow (a := -(1/(L:ℝ)^2)) (by linarith) 6
    rw [← sub_eq_add_neg] at hk
    unfold shrink
    norm_num at hk
    simp only [div_eq_mul_inv, one_mul]
    linarith only [hk]
  have hreal : |(z ^ 2).re| ≤ ‖z‖ ^ 2 := by
    exact (Complex.abs_re_le_norm (z ^ 2)).trans_eq (norm_pow _ _)
  have hpos : 0 ≤ aW * ‖z‖^2 + bW * (z^2).re := by
    unfold aW bW
    linarith [(abs_le.mp hreal).1, sq_nonneg ‖z‖]
  have hq := mul_nonneg (sub_nonneg.mpr hs2) hpos
  have h6 := (mul_le_of_le_one_right (sub_nonneg.mpr hs6)
    (pow_le_one₀ (n := 6) (norm_nonneg z) hz)).trans hsmall
  unfold tripleRes
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs, mul_pow, mul_pow,
    mul_pow, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  linarith only [hq, h6]

private theorem res_cont : Continuous tripleRes := by
  unfold tripleRes
  fun_prop

private theorem int_aux (N L : ℕ) (A : Set ℝ) (f : ℂ → ℝ) (hf : Continuous f) :
    IntegrableOn (fun t => ‖S N t‖^2 * f (Z L t)) (Set.Ioc (0:ℝ) 1 ∩ A) :=
  (((S_continuous N).norm.pow 2).mul (hf.comp (Z_continuous L))).integrableOn_Ioc.mono_set
    Set.inter_subset_left

theorem residual_eq (N L : ℕ) (A : Set ℝ) :
    int N L A tripleRes = int N L A (moment 3 3) -
      aW * int N L A (moment 1 1) - bW * int N L A (moment 2 0) := by
  have h33 := int_aux N L A (fun z => ‖z‖^6) (by fun_prop)
  have h11 := (int_aux N L A (fun z => ‖z‖^2) (by fun_prop)).const_mul aW
  have h20 := (int_aux N L A (fun z => (z^2).re) (by fun_prop)).const_mul bW
  rw [int33, int11, int20, int]
  have ht (t : ℝ) : ‖S N t‖^2 * tripleRes (Z L t) =
      ‖S N t‖^2 * ‖Z L t‖^6 -
       aW * (‖S N t‖^2 * ‖Z L t‖^2) - bW * (‖S N t‖^2 * ((Z L t)^2).re) := by
    unfold tripleRes; ring
  simp_rw [ht]
  rw [integral_sub (h33.sub' h11) h20, integral_sub h33 h11, integral_const_mul,
    integral_const_mul]
  ring

theorem residual_split (N L : ℕ) (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    int N L A tripleRes =
      int N L (A ∩ B) tripleRes + int N L (A ∩ Bᶜ) tripleRes := by
  unfold int
  rw [← add_div, ← setIntegral_union]
  · have h : (Set.Ioc (0:ℝ) 1 ∩ (A ∩ B)) ∪ (Set.Ioc 0 1 ∩ (A ∩ Bᶜ)) =
        Set.Ioc 0 1 ∩ A := by
      rw [← Set.inter_union_distrib_left, ← Set.inter_union_distrib_left,
        Set.union_compl_self, Set.inter_univ]
    rw [h]
  · exact Set.disjoint_left.mpr fun _ h hh => hh.2.2 h.2.2
  · exact measurableSet_Ioc.inter (hA.inter hB.compl)
  · exact int_aux N L _ _ res_cont
  · exact int_aux N L _ _ res_cont

theorem residual_upper {N L : ℕ} (hL : 0 < L) (A : Set ℝ) :
    int N L A tripleRes ≤ 2 * int N L A (fun _ => 1) := by
  unfold int
  rw [← mul_div_assoc, ← integral_const_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine integral_mono (int_aux N L A _ res_cont)
    ((int_aux N L A _ continuous_const).const_mul _) ?_
  intro t
  dsimp
  have hh := (abs_le.mp (tripleRes_abs_le _ (Z_norm_le hL t))).2
  nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg ‖S N t‖)]

private theorem residual_good {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (hc : 3 ≤ cut N)
    (hm : (∫ t in Set.Ioc (0:ℝ) 1, ‖S N t‖ ^ 2) ≤ 2 * (N:ℝ) * Real.log N) :
    int N L ((maj N)ᶜ ∩ good L) tripleRes ≤ 6 / (L:ℝ)^2 * Real.log N := by
  have hper : Function.Periodic (fun t : ℝ => t ∈ (maj N)ᶜ) (1/3) := by
    intro t
    simp only [Set.mem_compl_iff, maj_periodic N t]
  have hg := minor_good (L := L) hc (maj N)ᶜ (maj_measurable N).compl hper
  let E := (maj N)ᶜ ∩ good L
  let f (z : ℂ) := tripleRes ((shrink L:ℂ) * z)
  let c := 6 / (L:ℝ)^2
  let U := Set.Ioc (0 : ℝ) 1 ∩ E
  have hF := int_aux N L E f (res_cont.comp (continuous_const.mul continuous_id))
  have hS : IntegrableOn (fun t => ‖S N t‖ ^ 2) (Set.Ioc (0:ℝ) 1) :=
    ((S_continuous N).norm.pow 2).integrableOn_Ioc
  have hU := hS.mono_set (Set.inter_subset_left (s := Set.Ioc (0:ℝ) 1) (t := E))
  have hS' : (∫ t in U, ‖S N t‖ ^ 2) ≤ 2 * (N:ℝ) * Real.log N :=
    (setIntegral_mono_set hS (ae_of_all _ fun t => sq_nonneg _)
      (ae_of_all _ fun t (ht : t ∈ U) => ht.1)).trans hm
  have hc' : 0 ≤ c := by unfold c; positivity
  apply (div_le_iff₀ (show 0 < 2 * (N:ℝ) by positivity)).mpr
  calc
    _ ≤ ∫ t in U, ‖S N t‖^2 * f (Z L t) + c * ‖S N t‖^2 := by
      apply integral_mono (int_aux N L E _ res_cont) (hF.add (hU.const_mul _))
      intro t
      dsimp
      have ht : tripleRes (Z L t) ≤ f (Z L t) + c := contracted hL _ (Z_norm_le hL t)
      linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg ‖S N t‖)]
    _ ≤ _ := by
      rw [integral_add hF (hU.const_mul _), integral_const_mul]
      exact (add_le_add hg (mul_le_mul_of_nonneg_left hS' hc')).trans_eq (by unfold c; ring)

theorem residual_control (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, Range N L →
      int N L Set.univ tripleRes ≤ int N L (maj N) tripleRes + ε +
        2 * int N L ((maj N)ᶜ ∩ (good L)ᶜ) (fun _ => 1) := by
  have hlt := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (30 / ε)
  filter_upwards [eventually_ge_atTop 1, range_eventually (eventually_ge_atTop 1),
      cut_tendsto.eventually_ge_atTop 3, full_S_mass, range_eventually hlt] with N hN hp hc hm hh
  intro L hr
  have hL := hp L hr
  have hg := residual_good hN hL hc hm
  have hlog := log_le_of_range hN hL hr
  have he : 6 / (L:ℝ)^2 * Real.log N ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have ht : 30 ≤ (L:ℝ) * ε := (div_le_iff₀ hε).mp (hh L hr)
    linarith only [hlog, mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg L)]
  rw [residual_split N L _ (maj N) MeasurableSet.univ (maj_measurable N),
    Set.univ_inter, Set.univ_inter, residual_split N L _ (good L)
      (maj_measurable N).compl (good_measurable L), ← add_assoc]
  exact add_le_add (add_le_add le_rfl (hg.trans he)) (residual_upper hL _)

end GBLin.LongArc

end
