import Mathlib
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.Cells
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.Count
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Marks

/-!
Block B-Min-7: size bounds.  The norm bounds for the edge weights are copied (with the
parameter changes of Transfer/Defs) from the verified module
Conjectures.Goldbach.ChowlaHadicMomentTransfer (origin/main 94ecfa98c), section G17; the
bound `V ≥ 30^(-k)` comes from KcThm26.MinRed.Vi_bounds (Minor/Red/Marks).  The size bounds of
the last section are new: every size is at most `exp(A (J + R + 1) T)` with `T = 2 k L^θ₂`,
which is `exp(O(L^(ϱ + θ₂)))`.
-/

namespace KcShift95.Transfer
open KcSec10.W

open scoped BigOperators
open Classical
open KcThm26 (markSet Vmass AY majorArcs Family IsBump IsCutoff FiberEquiStmt)
open ChowlaMT (distInt r_rel Pset Sg repIdx apOf bpOf boxSet toNat2 bigBox cellBox
  mixedCells mixed1D testAgree depPts G18a_c G18a_add G18a_mul G18a_pow G17_prod_le)

variable (P : PrmW)

/-! ## S1. Norms of the weights -/

theorem G17_norm_H_min_rel_le (hP : HypW P) (u : ℤ) (a b : ℕ) : ‖H_min_rel P u a b‖ ≤ 1 := by
  unfold H_min_rel
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP.hψ _).1]
  have hvol : MeasureTheory.volume (m_arc P) ≤ 1 := by
    calc MeasureTheory.volume (m_arc P) ≤ MeasureTheory.volume (Set.Icc (0 : ℝ) 1) :=
          MeasureTheory.measure_mono Set.sdiff_subset
      _ = 1 := by rw [Real.volume_Icc]; norm_num
  have hfin : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (m_arc P)) := by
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
    (μ := MeasureTheory.volume.restrict (m_arc P)) (C := (1 : ℝ))
    (MeasureTheory.ae_of_all _ hbd)
  rw [one_mul, MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ] at h1
  have h2 : (MeasureTheory.volume (m_arc P)).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hvol
    simpa using this
  calc P.ψ ((u : ℝ) / (P.Y : ℝ)) * ‖MeasureTheory.integral _ _‖ ≤ 1 * 1 :=
        mul_le_mul (hP.hψ _).2 (h1.trans h2) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem G17_one_le_30pow_mul (hV : ((1 : ℝ) / 30) ^ P.k ≤ Vp P) : 1 ≤ (30 : ℝ) ^ P.k * Vp P := by
  have h := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ 30 ^ P.k)
  rwa [← mul_pow, show (30 : ℝ) * (1 / 30) = 1 by norm_num, one_pow] at h

theorem G17_norm_relEdge0_le (hP : HypW P) (hV : ((1 : ℝ) / 30) ^ P.k ≤ Vp P)
    (u u' : (ℤ × ℤ) × ℕ) (hd : P.D ≤ Nat.gcd u.2 u'.2) :
    ‖relEdge0 P u u'‖ ≤ (30 : ℝ) ^ P.k := by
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
  have heq : relEdge0 P u u' =
      ((1 / ((((JJ P : ℝ) + 1) ^ P.k) * Vp P) * ((P.D : ℝ) / (Nat.gcd u.2 u'.2 : ℝ)) *
        P.η (((u'.2 / Nat.gcd u.2 u'.2 : ℕ) : ℝ) / (P.Y : ℝ)) *
        P.η (((u.2 / Nat.gcd u.2 u'.2 : ℕ) : ℝ) / (P.Y : ℝ)) : ℝ) : ℂ) *
      H_min_rel P ((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (Nat.gcd u.2 u'.2 : ℤ))
        (u'.2 / Nat.gcd u.2 u'.2) (u.2 / Nat.gcd u.2 u'.2) := by
    unfold relEdge0
    push_cast
    ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact G17_prod_le _ _ _ _ _ _ hA0 hA hDd0 hDd (hP.hη _).1 (hP.hη _).2 (hP.hη _).1 (hP.hη _).2
    (norm_nonneg _) (G17_norm_H_min_rel_le P hP _ _ _)

theorem G17_norm_relEdge_le (hP : HypW P) (hV : ((1 : ℝ) / 30) ^ P.k ≤ Vp P)
    (u u' : (ℤ × ℤ) × ℕ) (hd : P.D ≤ Nat.gcd u.2 u'.2) :
    ‖relEdgeW P u u'‖ ≤ (30 : ℝ) ^ P.k := by
  rw [relEdgeW_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := zero_one_mem_Icc (setInd_mem P.U (u'.2 / Nat.gcd u.2 u'.2))
  have h2 := zero_one_mem_Icc (setInd_mem P.U (u.2 / Nat.gcd u.2 u'.2))
  have h12 : |setInd P.U (u'.2 / Nat.gcd u.2 u'.2) * setInd P.U (u.2 / Nat.gcd u.2 u'.2)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
    exact mul_le_one_aux h1.2 h2.1 h2.2
  have h3 := G17_norm_relEdge0_le P hP hV u u' hd
  calc _ ≤ 1 * (30 : ℝ) ^ P.k := mul_le_mul h12 h3 (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem norm_wt_le (hP : HypW P) (hV : ((1 : ℝ) / 30) ^ P.k ≤ Vp P)
    {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) : ‖wtW P γ‖ ≤ WtB P := by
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
  have hprod : ‖∏ j : Fin (2 * RR P), relEdgeW P (γ j.castSucc) (γ j.succ)‖ ≤
      ((30 : ℝ) ^ P.k) ^ (2 * RR P) := by
    rw [norm_prod]
    calc ∏ j : Fin (2 * RR P), ‖relEdgeW P (γ j.castSucc) (γ j.succ)‖
        ≤ ∏ _j : Fin (2 * RR P), (30 : ℝ) ^ P.k :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun j _ => G17_norm_relEdge_le P hP hV _ _ (hloop j).2.2.1)
      _ = ((30 : ℝ) ^ P.k) ^ (2 * RR P) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold wtW WtB
  rw [norm_mul]
  exact mul_le_mul hκ hprod (norm_nonneg _) (by positivity)

/-! ## S2. The family, `V`, `Y`, `J` and `R` -/

theorem hyp_family (hP : HypW P) : Family P.H P.k P.lam 2 P.θ₂ :=
  ⟨hP.hlam1, hP.hlamk, hP.hlam7⟩

theorem Vp_lower (hP : HypW P) (hL : Real.exp 20 ≤ Lg P) : ((1 : ℝ) / 30) ^ P.k ≤ Vp P := by
  have fam := hyp_family P hP
  obtain ⟨h40, h2k, hsub⟩ := KcThm26.MinRed.family_large fam le_rfl hP.hθ1 hL
  exact (KcThm26.MinRed.Vi_bounds fam (by norm_num) hP.hH h40 h2k hsub).2.1

theorem Y_le_Ymax (hP : HypW P) : (P.Y : ℝ) ≤ Ymax P := by
  obtain ⟨a, ha⟩ := hP.hAY
  have hab := mem_A_Y_bounds P ha
  have hInA : KcThm26.InA P.H P.k P.lam a := by
    unfold A_Y AY at ha
    exact (Finset.mem_filter.mp ha).2
  have hdisj : ∀ i j : Fin P.k, i ≠ j →
      Disjoint (markSet P.H P.k P.lam i) (markSet P.H P.k P.lam j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact G6_mark_disjoint P hP hij h1 h2
  obtain ⟨f, hf, rfl⟩ := (KcThm26.MinRed.inA_iff_prod hdisj _).mp hInA
  have hprod : isProdOn P Finset.univ (∏ i, f i) := ⟨f, fun i _ => hf i, rfl⟩
  have h1 := isProdOn_le P hP hprod
  have h2 : (P.Y : ℝ) ≤ ((∏ i, f i : ℕ) : ℝ) := by exact_mod_cast hab.1
  linarith

theorem Lg_pos (hP : HypW P) : 1 < Lg P := G15_one_lt_Lg P hP

theorem JJ_le (hP : HypW P) : (JJ P : ℝ) ≤ (Lg P) ^ P.ι := by
  unfold JJ
  exact Nat.floor_le (Real.rpow_nonneg (by linarith [Lg_pos P hP]) _)

theorem RR_le (hP : HypW P) : (RR P : ℝ) ≤ (Lg P) ^ P.ϱ := by
  have hL := Lg_pos P hP
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hϱ : 0 < P.ϱ := by linarith [hP.hθ0, hP.hι, hP.hϱι]
  have hx : 0 ≤ P.ϱ * Real.log (Lg P) / Real.log 2 :=
    div_nonneg (mul_nonneg hϱ.le (Real.log_nonneg hL.le)) hlog2.le
  have hn := Nat.floor_le hx
  unfold RR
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

/-- the size scale `T = 2 k L^θ₂`, so that `Ymax = exp T` -/
def Tsz : ℝ := 2 * (P.k : ℝ) * (Lg P) ^ P.θ₂

/-- the constant of the size bounds -/
def Abig : ℝ := 2 ^ P.k + 1000000000 * (P.k : ℝ)

end

/-- `a ≤ exp(x T)` with `a, x ≥ 0` -/
abbrev Sz (T a x : ℝ) : Prop := 0 ≤ a ∧ 0 ≤ x ∧ a ≤ Real.exp (x * T)

theorem sz_final {T a x X : ℝ} (h : Sz T a x) (hx : x ≤ X) (hT : 0 ≤ T) :
    a ≤ Real.exp (X * T) :=
  h.2.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx hT))

theorem Tsz_ge (hP : HypW P) : 2 ≤ Tsz P := by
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

theorem sz_Y (hP : HypW P) : Sz (Tsz P) (P.Y : ℝ) 1 :=
  ⟨Nat.cast_nonneg _, zero_le_one, (Y_le_Ymax P hP).trans (Ymax_eq P).le⟩

theorem sz_D (hP : HypW P) : Sz (Tsz P) (P.D : ℝ) (((2 * JJ P : ℕ) : ℝ) * (4 + 1)) := by
  have hT1 : 1 ≤ Tsz P := by linarith [Tsz_ge P hP]
  have h4Y := G18a_mul (G18a_c 4 _ (by norm_num) hT1) (sz_Y P hP)
  have hp := G18a_pow h4Y (2 * JJ P)
  have hD : (P.D : ℝ) ≤ (4 * (P.Y : ℝ)) ^ (2 * JJ P) := by exact_mod_cast hP.hDhi
  exact ⟨Nat.cast_nonneg _, hp.2.1, hD.trans hp.2.2⟩

theorem W_real : ((W_bound P : ℤ) : ℝ) = 2 ^ 18 * (RR P : ℝ) * (P.D : ℝ) * (P.Y : ℝ) := by
  unfold W_bound
  push_cast
  ring

theorem sz_R (hP : HypW P) : Sz (Tsz P) (RR P : ℝ) (RR P : ℝ) := by
  have hT1 : 1 ≤ Tsz P := by linarith [Tsz_ge P hP]
  have hR0 : (0 : ℝ) ≤ RR P := Nat.cast_nonneg _
  refine ⟨hR0, hR0, ?_⟩
  have h1 := Real.add_one_le_exp ((RR P : ℝ) * Tsz P)
  nlinarith

theorem exp_le_Lam (hP : HypW P)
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

theorem size_Sg (hP : HypW P) :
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

theorem size_Nmin (hP : HypW P) :
    NminB P ≤ Real.exp (Abig P * ((JJ P : ℝ) + (RR P : ℝ) + 1) * Tsz P) := by
  have hT1 : 1 ≤ Tsz P := by linarith [Tsz_ge P hP]
  have hW := G18a_mul (G18a_mul (G18a_mul (G18a_c (2 ^ 18) _ (by norm_num) hT1) (sz_R P hP))
    (sz_D P hP)) (sz_Y P hP)
  have h := G18a_add hT1 (G18a_mul (G18a_c 92 _ (by norm_num) hT1) hW)
    (G18a_c 92 _ (by norm_num) hT1)
  have e : NminB P = 92 * (2 ^ 18 * (RR P : ℝ) * (P.D : ℝ) * (P.Y : ℝ)) + 92 := by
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

theorem size_Gam (hP : HypW P) :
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
    have hg := Gn_cast P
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

theorem size_Wt (hP : HypW P) (hJT : (JJ P : ℝ) + 1 ≤ Real.exp (1 * Tsz P)) :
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

set_option maxHeartbeats 2000000 in
theorem size_XB (hP : HypW P) :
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
  have hW1 := G18a_mul (G18a_c 520000 _ (by norm_num) hT1)
    (G18a_add hT1 hW (G18a_c 1 _ (by norm_num) hT1))
  have hE : 0 ≤ Real.exp ((Lg P) ^ P.θ₂) ∧ (0 : ℝ) ≤ 1 ∧
      Real.exp ((Lg P) ^ P.θ₂) ≤ Real.exp (1 * Tsz P) := by
    refine ⟨(Real.exp_pos _).le, zero_le_one, Real.exp_le_exp.mpr ?_⟩
    have hk : (1 : ℝ) ≤ P.k := by exact_mod_cast hP.hk
    have h0 : 0 ≤ (Lg P) ^ P.θ₂ :=
      Real.rpow_nonneg (le_of_lt (lt_trans zero_lt_one (Lg_pos P hP))) _
    unfold Tsz
    nlinarith
  have hZB := G18a_mul (G18a_mul hE (sz_D P hP)) hY
  have hZ := G18a_mul hZB (G18a_mul (G18a_c 160000000 _ (by norm_num) hT1)
    (G18a_add hT1 hW (G18a_c 1 _ (by norm_num) hT1)))
  have hRR : 0 ≤ 2 * (RR P : ℝ) + 1 := by positivity
  have h := G18a_mul (G18a_c (2 * (RR P : ℝ) + 1) _ hRR hT1)
    (G18a_add hT1 (G18a_add hT1 hW1 hin) hZ)
  have e : XB P = (2 * (RR P : ℝ) + 1) *
      (520000 * ((2 ^ 18 * (RR P : ℝ) * (P.D : ℝ) * (P.Y : ℝ)) + 1) + 2 * (1 + TB1 P *
        (2 * (512 * TB2 P + 4))) +
        Real.exp ((Lg P) ^ P.θ₂) * (P.D : ℝ) * (P.Y : ℝ) *
          (160000000 * ((2 ^ 18 * (RR P : ℝ) * (P.D : ℝ) * (P.Y : ℝ)) + 1))) := by
    unfold XB ZB; rw [W_real]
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

end KcShift95.Transfer
