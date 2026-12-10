import Mathlib
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Minor.Transfer.Cells
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Minor.Transfer.Count

/-!
# Size bounds and uniform-in-N lower bound for `VmassX` in `MinTransferXStmt`

Adapts `KcShiftMTS` (`TypeII/C2/Transfer/Size.lean`) to `markSetX`, proving
`(1 / 30)^k ≤ VmassX` uniformly for all `0 < |N| ≤ x` whenever `4 ≤ log x`, `40 ≤ lam 1`,
and `2 log x exp(-lam 1) ≤ 1 / 120`.
-/

namespace KcShift148.Minor.Tr

open scoped BigOperators
open Classical
open ChowlaMT (distInt r_rel Pset Sg repIdx apOf bpOf boxSet toNat2 bigBox cellBox
  mixedCells mixed1D testAgree depPts G18a_c G18a_add G18a_mul G18a_pow G17_prod_le)

variable (P : Prm)

/-! ## S1. Norms of the weights -/

theorem G17_norm_H_min_rel_le (hP : Hyp P) (u : ℤ) (a b : ℕ) : ‖H_min_rel P u a b‖ ≤ 1 := by
  unfold H_min_rel KcShiftTII.HminRel
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP.hψ _).1]
  have hvol : MeasureTheory.volume (KcShiftTII.minorArcs (Real.log P.x) P.A₀ P.Y) ≤ 1 := by
    calc MeasureTheory.volume (KcShiftTII.minorArcs (Real.log P.x) P.A₀ P.Y) ≤
          MeasureTheory.volume (Set.Icc (0 : ℝ) 1) :=
          MeasureTheory.measure_mono Set.sdiff_subset
      _ = 1 := by rw [Real.volume_Icc]; norm_num
  have hfin : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (KcShiftTII.minorArcs (Real.log P.x) P.A₀ P.Y)) := by
    constructor
    rw [MeasureTheory.Measure.restrict_apply_univ]
    exact lt_of_le_of_lt hvol ENNReal.one_lt_top
  have hbd : ∀ θ : ℝ, ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
      (((u - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ))‖ ≤ 1 := by
    intro θ
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (((u - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ) =
        ((2 * Real.pi * θ * ((u - (b : ℤ) + (a : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have h1 := MeasureTheory.norm_integral_le_of_norm_le_const
    (μ := MeasureTheory.volume.restrict (KcShiftTII.minorArcs (Real.log P.x) P.A₀ P.Y))
    (C := (1 : ℝ)) (MeasureTheory.ae_of_all _ hbd)
  rw [one_mul, MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ] at h1
  have h2 : (MeasureTheory.volume (KcShiftTII.minorArcs (Real.log P.x) P.A₀ P.Y)).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hvol
    simpa using this
  calc P.ψ ((u : ℝ) / (P.Y : ℝ)) * ‖MeasureTheory.integral _ _‖ ≤ 1 * 1 :=
        mul_le_mul (hP.hψ _).2 (h1.trans h2) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem G17_one_le_30pow_mul (hV : ((1 : ℝ) / 30) ^ P.k ≤ Vp P) : 1 ≤ (30 : ℝ) ^ P.k * Vp P := by
  have h := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ 30 ^ P.k)
  rwa [← mul_pow, show (30 : ℝ) * (1 / 30) = 1 by norm_num, one_pow] at h

theorem G17_norm_relEdge_le (hP : Hyp P) (hV : ((1 : ℝ) / 30) ^ P.k ≤ Vp P)
    (u u' : (ℤ × ℤ) × ℕ) (hd : P.D ≤ Nat.gcd u.2 u'.2) :
    ‖relEdge P u u'‖ ≤ (30 : ℝ) ^ P.k := by
  have hVpos : 0 < Vp P := lt_of_lt_of_le (by positivity) hV
  have hJ : (1 : ℝ) ≤ ((JJ P : ℝ) + 1) ^ P.k :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg (JJ P) : (0 : ℝ) ≤ JJ P)])
  have h30 := G17_one_le_30pow_mul P hV
  have hA : 1 / ((((JJ P : ℝ) + 1) ^ P.k) * Vp P) ≤ 30 ^ P.k := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : (0 : ℝ) ≤ 30 ^ P.k * Vp P := by positivity
    nlinarith
  have hA0 : 0 ≤ 1 / ((((JJ P : ℝ) + 1) ^ P.k) * Vp P) := by positivity
  have hDd : (P.D : ℝ) / (Nat.gcd u.2 u'.2 : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hd) (Nat.cast_nonneg _)
  have hDd0 : 0 ≤ (P.D : ℝ) / (Nat.gcd u.2 u'.2 : ℝ) := by positivity
  have heq : relEdge P u u' =
      (((1 / ((((JJ P : ℝ) + 1) ^ P.k) * Vp P) * ((P.D : ℝ) / (Nat.gcd u.2 u'.2 : ℝ)) *
        P.η (((u'.2 / Nat.gcd u.2 u'.2 : ℕ) : ℝ) / (P.Y : ℝ)) *
        P.η (((u.2 / Nat.gcd u.2 u'.2 : ℕ) : ℝ) / (P.Y : ℝ)) : ℝ) : ℂ) *
      H_min_rel P ((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (Nat.gcd u.2 u'.2 : ℤ))
        (u'.2 / Nat.gcd u.2 u'.2) (u.2 / Nat.gcd u.2 u'.2)) *
      (P.h (u'.2 / Nat.gcd u.2 u'.2) * star (P.h (u.2 / Nat.gcd u.2 u'.2))) := by
    unfold relEdge
    push_cast
    ring
  have hhh : ‖P.h (u'.2 / Nat.gcd u.2 u'.2) * star (P.h (u.2 / Nat.gcd u.2 u'.2))‖ ≤ 1 := by
    rw [norm_mul, norm_star]
    have h1 := hP.hh (u'.2 / Nat.gcd u.2 u'.2)
    have h2 := hP.hh (u.2 / Nat.gcd u.2 u'.2)
    nlinarith [norm_nonneg (P.h (u'.2 / Nat.gcd u.2 u'.2))]
  rw [heq, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) hhh).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact G17_prod_le _ _ _ _ _ _ hA0 hA hDd0 hDd (hP.hη _).1 (hP.hη _).2 (hP.hη _).1 (hP.hη _).2
    (norm_nonneg _) (G17_norm_H_min_rel_le P hP _ _ _)

theorem norm_wt_le (hP : Hyp P) (hV : ((1 : ℝ) / 30) ^ P.k ≤ Vp P)
    {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) : ‖wt P γ‖ ≤ WtB P := by
  have hVpos : 0 < Vp P := lt_of_lt_of_le (by positivity) hV
  have hloop := (Finset.mem_filter.mp hγ).2.2.2.1
  have hκ : ‖(κ_J P : ℂ)‖ ≤
      ((Nat.factorial (JJ P + 1) : ℕ) : ℝ) ^ P.k * (30 : ℝ) ^ (P.k * (JJ P + 1)) := by
    have hκ0 : 0 ≤ κ_J P := by unfold κ_J; positivity
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ0]
    unfold κ_J
    rw [div_le_iff₀ (by positivity)]
    have h30 : 1 ≤ (30 : ℝ) ^ (P.k * (JJ P + 1)) * Vp P ^ (JJ P + 1) := by
      rw [pow_mul, ← mul_pow]
      exact one_le_pow₀ (G17_one_le_30pow_mul P hV)
    have hf : 0 ≤ ((Nat.factorial (JJ P + 1) : ℕ) : ℝ) ^ P.k := by positivity
    nlinarith
  have hprod : ‖∏ j : Fin (2 * RR P), relEdge P (γ j.castSucc) (γ j.succ)‖ ≤
      ((30 : ℝ) ^ P.k) ^ (2 * RR P) := by
    rw [norm_prod]
    calc ∏ j : Fin (2 * RR P), ‖relEdge P (γ j.castSucc) (γ j.succ)‖
        ≤ ∏ _j : Fin (2 * RR P), (30 : ℝ) ^ P.k :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun j _ => G17_norm_relEdge_le P hP hV _ _ (hloop j).2.2.1)
      _ = ((30 : ℝ) ^ P.k) ^ (2 * RR P) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold wt WtB
  rw [norm_mul]
  exact mul_le_mul hκ hprod (norm_nonneg _) (by positivity)

/-! ## S2. The family, `V`, `Y`, `J` and `R` -/

theorem V_i_lower (hP : Hyp P) (h40 : 40 ≤ P.lam 1)
    (hsmall : 2 * Lg P * Real.exp (-P.lam 1) ≤ 1 / 120) (i : Fin P.k) :
    (1 : ℝ) / 30 ≤ V_i P i := by
  set T : ℝ := P.lam ((i : ℕ) + 1) with hTdef
  have hi := i.isLt
  have hT1 : P.lam 1 ≤ T := lam_mono P hP le_rfl (by omega) (by omega)
  have hTk : T ≤ P.lam P.k := lam_mono P hP (by omega) (by omega) le_rfl
  have hge := KcThm26.MinRed.sum_inv_primes_exp_interval_ge (le_trans h40 hT1)
  set S_all := (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter
    (fun p : ℕ => Nat.Prime p ∧ Real.exp T < (p : ℝ)) with hSall
  set S_div := S_all.filter (fun p : ℕ => p ∣ P.N.natAbs) with hSdiv
  have hsub : S_all \ S_div ⊆ P_i P i := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    have hnd' : ¬ (p ∣ P.N.natAbs) := fun h => hp.2 (Finset.mem_filter.mpr ⟨hp.1, h⟩)
    have hpall := hp.1
    rw [hSall, Finset.mem_filter, Finset.mem_Icc] at hpall
    have hp_le : (p : ℝ) ≤ Real.exp (2 * T) :=
      le_trans (by exact_mod_cast hpall.1.2) (Nat.floor_le (by positivity))
    have hp_ceil : p ≤ Nat.ceil (Real.exp (2 * P.lam P.k)) :=
      Nat.cast_le.mp (hp_le.trans ((Real.exp_le_exp.mpr (by linarith)).trans (Nat.le_ceil _)))
    exact (mem_P_i P).mpr ⟨⟨hpall.1.1, hp_ceil⟩, hpall.2.1, hpall.2.2, hp_le, hnd'⟩
  have hSdiv_sub : S_div ⊆ P.N.natAbs.primeFactors := by
    intro p hp
    rw [hSdiv, Finset.mem_filter, hSall, Finset.mem_filter] at hp
    exact Nat.mem_primeFactors.mpr ⟨hp.1.2.1, hp.2, Int.natAbs_ne_zero.mpr hP.hN0⟩
  have hcard_pf : (P.N.natAbs.primeFactors.card : ℝ) ≤ 2 * Lg P := by
    have h2pow : 2 ^ P.N.natAbs.primeFactors.card ≤ P.N.natAbs := by
      have hprod : ∏ p ∈ P.N.natAbs.primeFactors, p ∣ P.N.natAbs :=
        Nat.prod_primeFactors_dvd P.N.natAbs
      have hle1 : ∏ p ∈ P.N.natAbs.primeFactors, p ≤ P.N.natAbs :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hP.hN0)) hprod
      have hle2 : 2 ^ P.N.natAbs.primeFactors.card ≤ ∏ p ∈ P.N.natAbs.primeFactors, p := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      exact hle2.trans hle1
    have h2r : (2 : ℝ) ^ P.N.natAbs.primeFactors.card ≤ P.x :=
      le_trans (by exact_mod_cast h2pow) hP.hNx
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ P.N.natAbs.primeFactors.card) h2r
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    unfold Lg
    nlinarith [Nat.cast_nonneg (α := ℝ) P.N.natAbs.primeFactors.card]
  have hdiv_sum : ∑ p ∈ S_div, (1 : ℝ) / (p : ℝ) ≤ 1 / 120 := by
    calc ∑ p ∈ S_div, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ S_div, Real.exp (-P.lam 1) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [hSdiv, Finset.mem_filter, hSall, Finset.mem_filter] at hp
          have hgt : Real.exp (P.lam 1) < (p : ℝ) :=
            lt_of_le_of_lt (Real.exp_le_exp.mpr hT1) hp.1.2.2
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (Real.exp_pos _) hgt.le
      _ = (S_div.card : ℝ) * Real.exp (-P.lam 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (P.N.natAbs.primeFactors.card : ℝ) * Real.exp (-P.lam 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hSdiv_sub)
            (Real.exp_pos _).le
      _ ≤ (2 * Lg P) * Real.exp (-P.lam 1) :=
          mul_le_mul_of_nonneg_right hcard_pf (Real.exp_pos _).le
      _ ≤ 1 / 120 := hsmall
  have hsum_sdiff : ∑ p ∈ S_all \ S_div, (1 : ℝ) / (p : ℝ) + ∑ p ∈ S_div, (1 : ℝ) / (p : ℝ) =
      ∑ p ∈ S_all, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_sdiff (Finset.filter_subset _ _)
  have hmono_s : ∑ p ∈ S_all \ S_div, (1 : ℝ) / (p : ℝ) ≤ V_i P i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  linarith

theorem Vp_lower (hP : Hyp P) (h40 : 40 ≤ P.lam 1)
    (hsmall : 2 * Lg P * Real.exp (-P.lam 1) ≤ 1 / 120) :
    ((1 : ℝ) / 30) ^ P.k ≤ Vp P := by
  unfold Vp KcShift148.VmassX
  calc ((1 : ℝ) / 30) ^ P.k = ∏ _i : Fin P.k, ((1 : ℝ) / 30) := by
        rw [Finset.prod_const, Finset.card_fin]
    _ ≤ ∏ i : Fin P.k, V_i P i :=
        Finset.prod_le_prod₀ (fun _ _ => by norm_num)
          (fun i _ => V_i_lower P hP h40 hsmall i)

theorem Y_le_Ymax (hP : Hyp P) : (P.Y : ℝ) ≤ Ymax P := by
  obtain ⟨a, ha⟩ := hP.hAY
  have hab := mem_A_Y_bounds P ha
  have hInA : KcShift148.InAX P.x P.N P.k P.lam a := by
    unfold A_Y KcShift148.AYX at ha
    exact (Finset.mem_filter.mp ha).2
  have hdisj : ∀ i j : Fin P.k, i ≠ j →
      Disjoint (KcShift148.markSetX P.x P.N P.k P.lam i)
        (KcShift148.markSetX P.x P.N P.k P.lam j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact G6_mark_disjoint P hP hij h1 h2
  obtain ⟨f, hf, rfl⟩ := KcShift148.inAX_prod hdisj hInA
  have hprod : isProdOn P Finset.univ (∏ i, f i) := ⟨f, fun i _ => hf i, rfl⟩
  have h1 := isProdOn_le P hP hprod
  have h2 : (P.Y : ℝ) ≤ ((∏ i, f i : ℕ) : ℝ) := by exact_mod_cast hab.1
  linarith

theorem Lg_pos (hP : Hyp P) : 1 < Lg P := G15_one_lt_Lg P hP

theorem JJ_le (hP : Hyp P) : (JJ P : ℝ) ≤ (Lg P) ^ P.ι := by
  unfold JJ KcShiftTII.Jpar
  have h1 := Lg_pos P hP
  unfold Lg at h1
  exact Nat.floor_le (Real.rpow_nonneg (by linarith) _)

theorem RR_le (hP : Hyp P) : (RR P : ℝ) ≤ (Lg P) ^ P.ϱ := by
  have hL := Lg_pos P hP
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hϱ : 0 < P.ϱ := by linarith [hP.hθ0, hP.hι, hP.hϱι]
  have hx : 0 ≤ P.ϱ * Real.log (Lg P) / Real.log 2 :=
    div_nonneg (mul_nonneg hϱ.le (Real.log_nonneg hL.le)) hlog2.le
  have hn := Nat.floor_le hx
  unfold RR KcShiftTII.Rpar
  push_cast
  calc (2 : ℝ) ^ ⌊P.ϱ * Real.log (Lg P) / Real.log 2⌋₊
      = Real.exp ((⌊P.ϱ * Real.log (Lg P) / Real.log 2⌋₊ : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    _ ≤ Real.exp (P.ϱ * Real.log (Lg P)) := by
        apply Real.exp_le_exp.mpr
        rwa [le_div_iff₀ hlog2] at hn
    _ = (Lg P) ^ P.ϱ := by
        rw [Real.rpow_def_of_pos (by linarith), mul_comm]

/-! ## S3. Sizes: everything is `exp(O((J + R + 1) L^θ₂))` -/

noncomputable section

/-- The size scale `T = 2 k L^θ₂`, so that `Ymax = exp T`. -/
def Tsz : ℝ := 2 * (P.k : ℝ) * (Lg P) ^ P.θ₂

/-- The constant of the size bounds. -/
def Abig : ℝ := 2 ^ P.k + 300000 * (P.k : ℝ)

end

/-- `a ≤ exp(x T)` with `a, x ≥ 0`. -/
abbrev Sz (T a x : ℝ) : Prop := 0 ≤ a ∧ 0 ≤ x ∧ a ≤ Real.exp (x * T)

theorem sz_final {T a x X : ℝ} (h : Sz T a x) (hx : x ≤ X) (hT : 0 ≤ T) :
    a ≤ Real.exp (X * T) :=
  h.2.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx hT))

theorem Tsz_ge (hP : Hyp P) : 2 ≤ Tsz P := by
  have hL := Lg_pos P hP
  have h1 : 1 ≤ (Lg P) ^ P.θ₂ := Real.one_le_rpow hL.le hP.hθ0.le
  have hk : (1 : ℝ) ≤ P.k := by exact_mod_cast hP.hk
  unfold Tsz
  nlinarith

theorem Ymax_eq : Ymax P = Real.exp (1 * Tsz P) := by
  unfold Ymax Tsz
  rw [one_mul]

theorem sz_Ymax : Sz (Tsz P) (Ymax P) 1 :=
  ⟨(Real.exp_pos _).le, zero_le_one, (Ymax_eq P).le⟩

theorem sz_Y (hP : Hyp P) : Sz (Tsz P) (P.Y : ℝ) 1 :=
  ⟨Nat.cast_nonneg _, zero_le_one, (Y_le_Ymax P hP).trans (Ymax_eq P).le⟩

theorem sz_D (hP : Hyp P) : Sz (Tsz P) (P.D : ℝ) (((2 * JJ P : ℕ) : ℝ) * (4 + 1)) := by
  have hT1 : 1 ≤ Tsz P := by linarith [Tsz_ge P hP]
  have h4Y := G18a_mul (G18a_c 4 _ (by norm_num) hT1) (sz_Y P hP)
  have hp := G18a_pow h4Y (2 * JJ P)
  have hD : (P.D : ℝ) ≤ (4 * (P.Y : ℝ)) ^ (2 * JJ P) := by exact_mod_cast hP.hDhi
  exact ⟨Nat.cast_nonneg _, hp.2.1, hD.trans hp.2.2⟩

theorem W_real : ((W_bound P : ℤ) : ℝ) = 2 ^ 18 * (RR P : ℝ) * (P.D : ℝ) * (P.Y : ℝ) := by
  unfold W_bound KcShiftTII.Wpar
  push_cast
  ring

theorem sz_R (hP : Hyp P) : Sz (Tsz P) (RR P : ℝ) (RR P : ℝ) := by
  have hT1 : 1 ≤ Tsz P := by linarith [Tsz_ge P hP]
  have hR0 : (0 : ℝ) ≤ RR P := Nat.cast_nonneg _
  refine ⟨hR0, hR0, ?_⟩
  have h1 := Real.add_one_le_exp ((RR P : ℝ) * Tsz P)
  nlinarith

theorem exp_le_Lam (hP : Hyp P)
    (hbig : 6 * (P.k : ℝ) * Abig P * (Lg P) ^ (P.ϱ + P.θ₂) ≤ (Lg P) ^ (sig P)) :
    Real.exp (Abig P * ((JJ P : ℝ) + (RR P : ℝ) + 1) * Tsz P) ≤ Lam P := by
  have hL := Lg_pos P hP
  have hL0 : 0 < Lg P := by linarith
  have hJ := JJ_le P hP
  have hR := RR_le P hP
  have hιϱ : P.ι ≤ P.ϱ := by linarith [hP.hθ0, hP.hϱι]
  have hϱ0 : 0 ≤ P.ϱ := by linarith [hP.hθ0, hP.hι, hP.hϱι]
  have h1 : (Lg P) ^ P.ι ≤ (Lg P) ^ P.ϱ := Real.rpow_le_rpow_of_exponent_le hL.le hιϱ
  have h2 : 1 ≤ (Lg P) ^ P.ϱ := Real.one_le_rpow hL.le hϱ0
  have hsum : (JJ P : ℝ) + (RR P : ℝ) + 1 ≤ 3 * (Lg P) ^ P.ϱ := by linarith
  have hA : 0 ≤ Abig P := by unfold Abig; positivity
  have hT0 : 0 ≤ Tsz P := by linarith [Tsz_ge P hP]
  unfold Lam
  apply Real.exp_le_exp.mpr
  have hmul : (Lg P) ^ (P.ϱ + P.θ₂) = (Lg P) ^ P.ϱ * (Lg P) ^ P.θ₂ := Real.rpow_add hL0 _ _
  have e : Tsz P = 2 * (P.k : ℝ) * (Lg P) ^ P.θ₂ := rfl
  calc Abig P * ((JJ P : ℝ) + (RR P : ℝ) + 1) * Tsz P ≤ Abig P * (3 * (Lg P) ^ P.ϱ) * Tsz P := by
        gcongr
    _ = 6 * (P.k : ℝ) * Abig P * (Lg P) ^ (P.ϱ + P.θ₂) := by rw [hmul, e]; ring
    _ ≤ _ := hbig

theorem size_Sg (hP : Hyp P) :
    ((8 * P.D * P.Y * (4 * P.Y) ^ (2 * RR P) : ℕ) : ℝ) ≤
      Real.exp (Abig P * ((JJ P : ℝ) + (RR P : ℝ) + 1) * Tsz P) := by
  have hT1 : 1 ≤ Tsz P := by linarith [Tsz_ge P hP]
  have h8 := G18a_mul (G18a_mul (G18a_c 8 _ (by norm_num) hT1) (sz_D P hP)) (sz_Y P hP)
  have h4 := G18a_pow (G18a_mul (G18a_c 4 _ (by norm_num) hT1) (sz_Y P hP)) (2 * RR P)
  have h := G18a_mul h8 h4
  have e : ((8 * P.D * P.Y * (4 * P.Y) ^ (2 * RR P) : ℕ) : ℝ) =
      8 * (P.D : ℝ) * (P.Y : ℝ) * (4 * (P.Y : ℝ)) ^ (2 * RR P) := by push_cast; ring
  rw [e]
  refine sz_final h ?_ (by linarith)
  have hk : (1 : ℝ) ≤ P.k := by exact_mod_cast hP.hk
  have hJ0 : (0 : ℝ) ≤ JJ P := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ RR P := Nat.cast_nonneg _
  have h2k : (0 : ℝ) ≤ 2 ^ P.k := by positivity
  unfold Abig
  push_cast
  nlinarith [mul_nonneg h2k (add_nonneg hJ0 hR0)]

theorem size_Nmin (hP : Hyp P) :
    NminB P ≤ Real.exp (Abig P * ((JJ P : ℝ) + (RR P : ℝ) + 1) * Tsz P) := by
  have hT1 : 1 ≤ Tsz P := by linarith [Tsz_ge P hP]
  have hW := G18a_mul (G18a_mul (G18a_mul (G18a_c (2 ^ 18) _ (by norm_num) hT1) (sz_R P hP))
    (sz_D P hP)) (sz_Y P hP)
  have h := G18a_add hT1 (G18a_mul (G18a_c 32 _ (by norm_num) hT1) hW)
    (G18a_c 32 _ (by norm_num) hT1)
  have e : NminB P = 32 * (2 ^ 18 * (RR P : ℝ) * (P.D : ℝ) * (P.Y : ℝ)) + 32 := by
    unfold NminB; rw [W_real]
  rw [e]
  refine sz_final h ?_ (by linarith)
  have hk : (1 : ℝ) ≤ P.k := by exact_mod_cast hP.hk
  have hJ0 : (0 : ℝ) ≤ JJ P := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ RR P := Nat.cast_nonneg _
  have h2k : (0 : ℝ) ≤ 2 ^ P.k := by positivity
  unfold Abig
  push_cast
  nlinarith [mul_nonneg h2k (add_nonneg hJ0 hR0)]

theorem size_Gam (hP : Hyp P) :
    (((Gn P + 1) * (8 * P.D * P.Y * Kst P ^ (2 * RR P)) : ℕ) : ℝ) ≤
      Real.exp (Abig P * ((JJ P : ℝ) + (RR P : ℝ) + 1) * Tsz P) := by
  have hT1 : 1 ≤ Tsz P := by linarith [Tsz_ge P hP]
  have hY := sz_Y P hP
  have hW := G18a_mul (G18a_mul (G18a_mul (G18a_c (2 ^ 18) _ (by norm_num) hT1) (sz_R P hP))
    (sz_D P hP)) hY
  have hG := G18a_add hT1 (G18a_mul (G18a_c 64 _ (by norm_num) hT1) hW)
    (G18a_c 1 _ (by norm_num) hT1)
  have h8 := G18a_mul (G18a_mul (G18a_c 8 _ (by norm_num) hT1) (sz_D P hP)) hY
  have h3 := G18a_add hT1 (G18a_mul (G18a_c 3 _ (by norm_num) hT1) hY)
    (G18a_c 1 _ (by norm_num) hT1)
  have h10 := G18a_add hT1 (G18a_mul (G18a_c 10 _ (by norm_num) hT1) hY)
    (G18a_c 1 _ (by norm_num) hT1)
  have hK := G18a_mul (G18a_mul (G18a_mul h3 h3) h10) (G18a_c 544 _ (by norm_num) hT1)
  have h := G18a_mul hG (G18a_mul h8 (G18a_pow hK (2 * RR P)))
  have e : (((Gn P + 1) * (8 * P.D * P.Y * Kst P ^ (2 * RR P)) : ℕ) : ℝ) =
      (64 * (2 ^ 18 * (RR P : ℝ) * (P.D : ℝ) * (P.Y : ℝ)) + 1) * (8 * (P.D : ℝ) * (P.Y : ℝ) *
        ((3 * (P.Y : ℝ) + 1) * (3 * (P.Y : ℝ) + 1) * (10 * (P.Y : ℝ) + 1) * 544) ^
          (2 * RR P)) := by
    have hg := Gn_cast P hP
    rw [W_real] at hg
    unfold Kst
    push_cast
    rw [hg]
  rw [e]
  refine sz_final h ?_ (by linarith)
  have hk : (1 : ℝ) ≤ P.k := by exact_mod_cast hP.hk
  have hJ0 : (0 : ℝ) ≤ JJ P := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ RR P := Nat.cast_nonneg _
  have h2k : (0 : ℝ) ≤ 2 ^ P.k := by positivity
  unfold Abig
  push_cast
  nlinarith [mul_nonneg h2k (add_nonneg hJ0 hR0), mul_nonneg (by linarith : (0 : ℝ) ≤ P.k - 1)
    (add_nonneg hJ0 hR0)]

theorem size_Wt (hP : Hyp P) (hJT : (JJ P : ℝ) + 1 ≤ Real.exp (1 * Tsz P)) :
    WtB P ≤ Real.exp (Abig P * ((JJ P : ℝ) + (RR P : ℝ) + 1) * Tsz P) := by
  have hT1 : 1 ≤ Tsz P := by linarith [Tsz_ge P hP]
  have sJ : Sz (Tsz P) ((JJ P : ℝ) + 1) 1 := ⟨by positivity, zero_le_one, hJT⟩
  have hp1 := G18a_pow sJ (JJ P + 1)
  have hfac : ((Nat.factorial (JJ P + 1) : ℕ) : ℝ) ≤ ((JJ P : ℝ) + 1) ^ (JJ P + 1) := by
    have := Nat.factorial_le_pow (JJ P + 1)
    exact_mod_cast this
  have hf : Sz (Tsz P) ((Nat.factorial (JJ P + 1) : ℕ) : ℝ) (((JJ P + 1 : ℕ) : ℝ) * 1) :=
    ⟨Nat.cast_nonneg _, hp1.2.1, hfac.trans hp1.2.2⟩
  have h := G18a_mul (G18a_mul (G18a_pow hf P.k)
    (G18a_pow (G18a_c 30 _ (by norm_num) hT1) (P.k * (JJ P + 1))))
    (G18a_pow (G18a_pow (G18a_c 30 _ (by norm_num) hT1) P.k) (2 * RR P))
  unfold WtB
  refine sz_final h ?_ (by linarith)
  have hk : (1 : ℝ) ≤ P.k := by exact_mod_cast hP.hk
  have hJ0 : (0 : ℝ) ≤ JJ P := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ RR P := Nat.cast_nonneg _
  have h2k : (0 : ℝ) ≤ 2 ^ P.k := by positivity
  have hk0 : (0 : ℝ) ≤ P.k := by linarith
  unfold Abig
  push_cast
  nlinarith [mul_nonneg h2k (add_nonneg hJ0 hR0), mul_nonneg hk0 hJ0, mul_nonneg hk0 hR0]

theorem size_XB (hP : Hyp P) :
    XB P ≤ Real.exp (Abig P * ((JJ P : ℝ) + (RR P : ℝ) + 1) * Tsz P) := by
  have hT1 : 1 ≤ Tsz P := by linarith [Tsz_ge P hP]
  have hY := sz_Y P hP
  have hW := G18a_mul (G18a_mul (G18a_mul (G18a_c (2 ^ 18) _ (by norm_num) hT1) (sz_R P hP))
    (sz_D P hP)) hY
  have h8 := G18a_mul (G18a_mul (G18a_c 8 _ (by norm_num) hT1) (sz_D P hP)) hY
  have hYm1 := G18a_add hT1 (sz_Ymax P) (G18a_c 1 _ (by norm_num) hT1)
  have hTB1 := G18a_add hT1 (G18a_mul h8 hY)
    (G18a_mul (G18a_mul (G18a_c (2 ^ P.k) _ (by positivity) hT1) (G18a_pow h8 2))
      (G18a_pow hYm1 3))
  have hTB2 := G18a_add hT1 (G18a_mul h8 hY) (G18a_mul h8 (G18a_pow hYm1 2))
  have hin := G18a_mul (G18a_c 2 _ (by norm_num) hT1)
    (G18a_add hT1 (G18a_c 1 _ (by norm_num) hT1) (G18a_mul hTB1
      (G18a_mul (G18a_c 2 _ (by norm_num) hT1)
        (G18a_add hT1 (G18a_mul (G18a_c 512 _ (by norm_num) hT1) hTB2)
          (G18a_c 4 _ (by norm_num) hT1)))))
  have hW1 := G18a_mul (G18a_c 10000 _ (by norm_num) hT1)
    (G18a_add hT1 hW (G18a_c 1 _ (by norm_num) hT1))
  have hRR : 0 ≤ 2 * (RR P : ℝ) + 1 := by positivity
  have h := G18a_mul (G18a_c (2 * (RR P : ℝ) + 1) _ hRR hT1) (G18a_add hT1 hW1 hin)
  have e : XB P = (2 * (RR P : ℝ) + 1) *
      (10000 * ((2 ^ 18 * (RR P : ℝ) * (P.D : ℝ) * (P.Y : ℝ)) + 1) + 2 * (1 + TB1 P *
        (2 * (512 * TB2 P + 4)))) := by
    unfold XB; rw [W_real]
  rw [e]
  unfold TB1 TB2
  refine sz_final h ?_ (by linarith)
  have hk : (1 : ℝ) ≤ P.k := by exact_mod_cast hP.hk
  have hJ0 : (0 : ℝ) ≤ JJ P := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ RR P := Nat.cast_nonneg _
  have h2k : (0 : ℝ) ≤ 2 ^ P.k := by positivity
  unfold Abig
  push_cast
  nlinarith [mul_nonneg h2k (add_nonneg hJ0 hR0), mul_nonneg (by linarith : (0 : ℝ) ≤ P.k - 1)
    (add_nonneg hJ0 hR0)]

end KcShift148.Minor.Tr
