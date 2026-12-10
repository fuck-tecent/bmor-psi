import Mathlib
import Conjectures.Goldbach.KcTargetThm12Existence.V26MinorTransferCells
import Conjectures.Goldbach.KcTargetThm12Existence.V26MinorTransferCount
import Conjectures.Goldbach.KcTargetThm12Existence.V26MinorRedMarks

-- From Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Transfer.Size.
section

/-!
Block B-Min-7: size bounds.  The norm bounds for the edge weights are copied (with the
parameter changes of Transfer/Defs) from the verified module
Conjectures.Goldbach.ChowlaHadicMomentTransfer (origin/main 94ecfa98c), section G17; the
bound `V ≥ 30^(-k)` comes from KcThm26.MinRed.Vi_bounds (Minor/Red/Marks).  The size bounds of
the last section are new: every size is at most `exp(A (J + R + 1) T)` with `T = 2 k L^θ₂`,
which is `exp(O(L^(ϱ + θ₂)))`.
-/

namespace KcThm26.MT

open scoped BigOperators
open Classical
open ChowlaMT (distInt r_rel Pset Sg repIdx apOf bpOf boxSet toNat2 bigBox cellBox
  mixedCells mixed1D testAgree depPts G18a_c G18a_add G18a_mul G18a_pow G17_prod_le)

variable (P : Prm)

/-! ## S1. Norms of the weights -/

theorem G17_norm_H_min_rel_le (hP : Hyp P) (u : ℤ) (a b : ℕ) : ‖H_min_rel P u a b‖ ≤ 1 := by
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
      ((1 / ((((JJ P : ℝ) + 1) ^ P.k) * Vp P) * ((P.D : ℝ) / (Nat.gcd u.2 u'.2 : ℝ)) *
        P.η (((u'.2 / Nat.gcd u.2 u'.2 : ℕ) : ℝ) / (P.Y : ℝ)) *
        P.η (((u.2 / Nat.gcd u.2 u'.2 : ℕ) : ℝ) / (P.Y : ℝ)) : ℝ) : ℂ) *
      H_min_rel P ((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (Nat.gcd u.2 u'.2 : ℤ))
        (u'.2 / Nat.gcd u.2 u'.2) (u.2 / Nat.gcd u.2 u'.2) := by
    unfold relEdge
    push_cast
    ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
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

theorem hyp_family (hP : Hyp P) : Family P.H P.k P.lam 2 P.θ₂ :=
  ⟨hP.hlam1, hP.hlamk, hP.hlam7⟩

theorem Vp_lower (hP : Hyp P) (hL : Real.exp 20 ≤ Lg P) : ((1 : ℝ) / 30) ^ P.k ≤ Vp P := by
  have fam := hyp_family P hP
  obtain ⟨h40, h2k, hsub⟩ := MinRed.family_large fam le_rfl hP.hθ1 hL
  exact (MinRed.Vi_bounds fam (by norm_num) hP.hH h40 h2k hsub).2.1

theorem Y_le_Ymax (hP : Hyp P) : (P.Y : ℝ) ≤ Ymax P := by
  obtain ⟨a, ha⟩ := hP.hAY
  have hab := mem_A_Y_bounds P ha
  have hInA : InA P.H P.k P.lam a := by
    unfold A_Y AY at ha
    exact (Finset.mem_filter.mp ha).2
  have hdisj : ∀ i j : Fin P.k, i ≠ j →
      Disjoint (markSet P.H P.k P.lam i) (markSet P.H P.k P.lam j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact G6_mark_disjoint P hP hij h1 h2
  obtain ⟨f, hf, rfl⟩ := (MinRed.inA_iff_prod hdisj _).mp hInA
  have hprod : isProdOn P Finset.univ (∏ i, f i) := ⟨f, fun i _ => hf i, rfl⟩
  have h1 := isProdOn_le P hP hprod
  have h2 : (P.Y : ℝ) ≤ ((∏ i, f i : ℕ) : ℝ) := by exact_mod_cast hab.1
  linarith

theorem Lg_pos (hP : Hyp P) : 1 < Lg P := G15_one_lt_Lg P hP

theorem JJ_le (hP : Hyp P) : (JJ P : ℝ) ≤ (Lg P) ^ P.ι := by
  unfold JJ
  exact Nat.floor_le (Real.rpow_nonneg (by linarith [Lg_pos P hP]) _)

theorem RR_le (hP : Hyp P) : (RR P : ℝ) ≤ (Lg P) ^ P.ϱ := by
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
def Abig : ℝ := 2 ^ P.k + 300000 * (P.k : ℝ)

end

/-- `a ≤ exp(x T)` with `a, x ≥ 0` -/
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

theorem W_real : ((W_bound P : ℤ) : ℝ) = 520 * (P.D : ℝ) * (P.Y : ℝ) + 20 := by
  unfold W_bound
  push_cast
  ring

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
  have hW := G18a_add hT1 (G18a_mul (G18a_mul (G18a_c 520 _ (by norm_num) hT1) (sz_D P hP))
    (sz_Y P hP)) (G18a_c 20 _ (by norm_num) hT1)
  have h := G18a_add hT1 (G18a_mul (G18a_c 32 _ (by norm_num) hT1) hW)
    (G18a_c 32 _ (by norm_num) hT1)
  have e : NminB P = 32 * (520 * (P.D : ℝ) * (P.Y : ℝ) + 20) + 32 := by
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
  have hW := G18a_add hT1 (G18a_mul (G18a_mul (G18a_c 520 _ (by norm_num) hT1) (sz_D P hP))
    hY) (G18a_c 20 _ (by norm_num) hT1)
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
      (64 * (520 * (P.D : ℝ) * (P.Y : ℝ) + 20) + 1) * (8 * (P.D : ℝ) * (P.Y : ℝ) *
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
  have hW := G18a_add hT1 (G18a_mul (G18a_mul (G18a_c 520 _ (by norm_num) hT1) (sz_D P hP))
    hY) (G18a_c 20 _ (by norm_num) hT1)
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
      (10000 * ((520 * (P.D : ℝ) * (P.Y : ℝ) + 20) + 1) + 2 * (1 + TB1 P *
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

end KcThm26.MT

end

-- From Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Transfer.
section

/-!
Block B-Min-7: Proposition 7.2 (averaging over the base points),
`KcThm26.minTransfer_of_fiber : FiberEquiStmt → MinTransferStmt`.

The assembly follows the verified module Conjectures.Goldbach.ChowlaHadicMomentTransfer
(origin/main 94ecfa98c, theorem ChowlaMT.main_def), except that the sum over the relative loops
runs only over the loops that can contribute, which are counted with one common `r`
(Transfer/Count), so that all sizes are `exp(O(L^(ϱ + θ₂)))` with `ϱ + θ₂ < 1`.
-/

namespace KcThm26.MT

open scoped BigOperators
open Classical
open ChowlaMT (distInt r_rel Pset Sg repIdx apOf bpOf boxSet toNat2 bigBox cellBox
  mixedCells mixed1D testAgree depPts grid_transfer combine_bound kappa_bounds G18b_H_of_L)

/-! ## M1. Eventual inequalities -/

theorem ev_rpow (a p q : ℝ) (hpq : p < q) :
    ∀ᶠ u : ℝ in Filter.atTop, a * u ^ p ≤ u ^ q := by
  filter_upwards [Filter.eventually_gt_atTop 0,
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < q - p)).eventually_ge_atTop a] with u hu ha
  have h : u ^ q = u ^ (q - p) * u ^ p := by rw [← Real.rpow_add hu]; congr 1; ring
  rw [h]
  exact mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hu.le _)

theorem final_core (c₀ C₀ E ϱ σ H u R : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hE : 0 < E)
    (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ < 1) (hH : 0 < H) (hHu : Real.log H = u) (hu1 : 1 ≤ u)
    (g4 : 64 * u ^ σ ≤ c₀ * u)
    (g5 : 2 * E * (2 / (1 - ϱ)) * u ^ (ϱ + (1 - ϱ) / 2) ≤ c₀ * u / 32)
    (g6 : Real.log (15 + 9 * C₀) ≤ c₀ * u / 32) (hR0 : 0 ≤ R) (hR : R ≤ u ^ ϱ) :
    Real.exp (u ^ σ) ≤ (⌈H ^ (c₀ / 4)⌉₊ : ℝ) ∧ Real.exp (u ^ σ) ≤ H ^ c₀ ∧
    Real.exp (u ^ σ) * Real.exp (u ^ σ) *
      (15 * Real.exp (u ^ σ) / (⌈H ^ (c₀ / 4)⌉₊ : ℝ) +
        ((⌈H ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Real.exp (u ^ σ) ^ 5 * H ^ (-c₀))) ≤
      u ^ (-(2 * R) * E) := by
  have hu0 : 0 < u := by linarith
  have hσ0 : 0 ≤ u ^ σ := Real.rpow_nonneg hu0.le _
  have hT : H ^ (c₀ / 4) = Real.exp (u * (c₀ / 4)) := by rw [Real.rpow_def_of_pos hH, hHu]
  have hHc : H ^ (-c₀) = Real.exp (u * (-c₀)) := by rw [Real.rpow_def_of_pos hH, hHu]
  have hH1 : H ^ c₀ = Real.exp (u * c₀) := by rw [Real.rpow_def_of_pos hH, hHu]
  have hc0u : 0 ≤ c₀ * u := by positivity
  have hΛX : Real.exp (u ^ σ) ≤ H ^ (c₀ / 4) := by
    rw [hT]; apply Real.exp_le_exp.mpr; nlinarith
  refine ⟨hΛX.trans (Nat.le_ceil _), ?_, ?_⟩
  · rw [hH1]; apply Real.exp_le_exp.mpr; nlinarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Real.exp (u ^ σ) := ⟨_, rfl⟩
  obtain ⟨X, hXd⟩ : ∃ X : ℝ, X = H ^ (c₀ / 4) := ⟨_, rfl⟩
  rw [← hΛ, ← hXd]
  rw [← hΛ, ← hXd] at hΛX
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; exact Real.one_le_exp hσ0
  have hX1 : 1 ≤ X := hΛ1.trans hΛX
  have hX0 : 0 < X := by linarith
  have hHX : H ^ (-c₀) * X ^ 4 = 1 := by
    rw [hHc, hXd, hT, ← Real.exp_nat_mul, ← Real.exp_add]
    norm_num
    ring_nf
  have hHc0 : 0 ≤ H ^ (-c₀) := by rw [hHc]; exact (Real.exp_pos _).le
  set Ng : ℝ := (⌈X⌉₊ : ℝ) with hNg
  have hNg1 : X ≤ Ng := Nat.le_ceil _
  have hNg2 : Ng < X + 1 := Nat.ceil_lt_add_one hX0.le
  have hNg0 : 0 < Ng := by linarith
  have ht1 : 15 * Λ / Ng ≤ 15 * Λ / X := by
    apply div_le_div_of_nonneg_left (by positivity) hX0 hNg1
  have hN3 : Ng ^ 3 + 1 ≤ 9 * X ^ 3 := by
    have h2 : Ng ≤ 2 * X := by linarith
    have h3 : Ng ^ 3 ≤ (2 * X) ^ 3 := pow_le_pow_left₀ hNg0.le h2 3
    have h4 : 1 ≤ X ^ 3 := one_le_pow₀ hX1
    nlinarith
  have ht2 : (Ng ^ 3 + 1) * (C₀ * Λ ^ 5 * H ^ (-c₀)) ≤ 9 * C₀ * Λ ^ 5 / X := by
    have hC5 : 0 ≤ C₀ * Λ ^ 5 * H ^ (-c₀) := by positivity
    calc (Ng ^ 3 + 1) * (C₀ * Λ ^ 5 * H ^ (-c₀)) ≤ 9 * X ^ 3 * (C₀ * Λ ^ 5 * H ^ (-c₀)) :=
          mul_le_mul_of_nonneg_right hN3 hC5
      _ = 9 * C₀ * Λ ^ 5 / X := by
          field_simp
          linear_combination hHX
  have hsum : Λ * Λ * (15 * Λ / Ng + (Ng ^ 3 + 1) * (C₀ * Λ ^ 5 * H ^ (-c₀))) ≤
      (15 + 9 * C₀) * Λ ^ 7 / X := by
    have hΛ3 : Λ ^ 3 ≤ Λ ^ 7 := pow_le_pow_right₀ hΛ1 (by norm_num)
    calc Λ * Λ * (15 * Λ / Ng + (Ng ^ 3 + 1) * (C₀ * Λ ^ 5 * H ^ (-c₀))) ≤
          Λ * Λ * (15 * Λ / X + 9 * C₀ * Λ ^ 5 / X) := by
          apply mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by positivity)
      _ = (15 * Λ ^ 3 + 9 * C₀ * Λ ^ 7) / X := by field_simp
      _ ≤ (15 * Λ ^ 7 + 9 * C₀ * Λ ^ 7) / X := by gcongr
      _ = (15 + 9 * C₀) * Λ ^ 7 / X := by ring
  refine hsum.trans ?_
  rw [div_le_iff₀ hX0]
  -- exponents
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hε : 0 < (1 - ϱ) / 2 := by linarith
  have hlog := Real.log_le_rpow_div hu0.le hε
  have hRlog : 2 * R * E * Real.log u ≤ c₀ * u / 32 := by
    have h1 : 2 * R * E * Real.log u ≤ 2 * E * u ^ ϱ * (u ^ ((1 - ϱ) / 2) / ((1 - ϱ) / 2)) := by
      have := mul_le_mul hR hlog hlogu (Real.rpow_nonneg hu0.le _)
      nlinarith
    have h2 : 2 * E * u ^ ϱ * (u ^ ((1 - ϱ) / 2) / ((1 - ϱ) / 2)) =
        2 * E * (2 / (1 - ϱ)) * u ^ (ϱ + (1 - ϱ) / 2) := by
      rw [Real.rpow_add hu0]
      field_simp
    linarith
  have hlhs : (15 + 9 * C₀) * Λ ^ 7 = Real.exp (Real.log (15 + 9 * C₀) + 7 * u ^ σ) := by
    rw [Real.exp_add, Real.exp_log (by positivity), hΛ, ← Real.exp_nat_mul]
    norm_num
  have hrhs : u ^ (-(2 * R) * E) * X = Real.exp (Real.log u * (-(2 * R) * E) + u * (c₀ / 4)) := by
    rw [Real.exp_add, Real.rpow_def_of_pos hu0, hXd, hT]
  rw [hlhs, hrhs]
  apply Real.exp_le_exp.mpr
  nlinarith

/-! ## M2. The main assembly -/

set_option maxHeartbeats 4000000 in
theorem main_def (hF : FiberEquiStmt) (θ₂ ι ϱ δ : ℝ) (k : ℕ) (E : ℝ)
    (hθ0 : 0 < θ₂) (hι : 0 < ι) (hϱι : θ₂ + ι < ϱ) (hϱ1 : ϱ < 1 - θ₂)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hk : 1 ≤ k) (hE : 0 < E) :
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ P : Prm, P.θ₂ = θ₂ → P.ι = ι → P.ϱ = ϱ → P.δ = δ →
      P.k = k → Hyp P → H₀ ≤ P.H →
      ‖T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ) - avgM P‖ ≤
        C * (Lg P) ^ (-(2 * (RR P : ℝ)) * E) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, Hc, hHc⟩ := cell_count_bound hF δ hδ0 hδ1
  set σ : ℝ := (1 + ϱ + θ₂) / 2 with hσ
  set A : ℝ := 2 ^ k + 300000 * (k : ℝ) with hA
  have hϱ1' : ϱ < 1 := by linarith
  have hev : ∀ᶠ u : ℝ in Filter.atTop, Real.exp 20 ≤ u ∧
      (4 / θ₂) * u ^ (θ₂ / 2) ≤ u ^ θ₂ ∧
      (6 * (k : ℝ) * A) * u ^ (ϱ + θ₂) ≤ u ^ σ ∧
      (64 / c₀) * u ^ σ ≤ u ^ (1 : ℝ) ∧
      (32 / c₀ * (2 * E * (2 / (1 - ϱ)))) * u ^ (ϱ + (1 - ϱ) / 2) ≤ u ^ (1 : ℝ) ∧
      32 / c₀ * Real.log (15 + 9 * C₀) ≤ u :=
    (Filter.eventually_ge_atTop _).and ((ev_rpow _ _ _ (by linarith)).and
      ((ev_rpow _ _ _ (by linarith)).and ((ev_rpow _ _ _ (by linarith)).and
        ((ev_rpow _ _ _ (by linarith)).and (Filter.eventually_ge_atTop _)))))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨Hl, hHl⟩ := G18b_H_of_L L₀
  refine ⟨1, one_pos, max 4 (max Hc Hl), le_max_left _ _, ?_⟩
  intro P hθ hιP hϱ hPδ hPk hP hHP
  obtain ⟨-, hHP⟩ := max_le_iff.mp hHP
  obtain ⟨hHc', hHl'⟩ := max_le_iff.mp hHP
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hL₀ (Lg P) (hHl P.H hHl')
  set u := Lg P with hu
  rw [Real.rpow_one] at g4 g5
  have hu1 : 1 < u := Lg_pos P hP
  have hu0 : 0 < u := by linarith
  have hHpos : (0 : ℝ) < (P.H : ℝ) := by
    have h4 : (4 : ℝ) ≤ (P.H : ℝ) := by exact_mod_cast hP.hH
    linarith
  -- sizes
  have hV := Vp_lower P hP g1
  have hsig : sig P = σ := by unfold sig; rw [hϱ, hθ]
  have hAb : Abig P = A := by unfold Abig; rw [hPk]
  have hbig : 6 * (P.k : ℝ) * Abig P * u ^ (P.ϱ + P.θ₂) ≤ u ^ (sig P) := by
    rw [hsig, hAb, hPk, hϱ, hθ]; exact g3
  have hLam := exp_le_Lam P hP hbig
  have hJT : (JJ P : ℝ) + 1 ≤ Real.exp (1 * Tsz P) := by
    have hJ := JJ_le P hP
    have hι1 : P.ι ≤ 1 := by linarith [hP.hθ0, hP.hϱι, hP.hϱ1]
    have hJu : (JJ P : ℝ) ≤ u := hJ.trans (by
      have := Real.rpow_le_rpow_of_exponent_le hu1.le hι1
      rwa [Real.rpow_one] at this)
    have hJ1 : 0 < (JJ P : ℝ) + 1 := by positivity
    have hlog := Real.log_le_rpow_div hJ1.le (by linarith : (0 : ℝ) < θ₂ / 2)
    have h2u : (JJ P : ℝ) + 1 ≤ 2 * u := by linarith
    have hp : ((JJ P : ℝ) + 1) ^ (θ₂ / 2) ≤ (2 * u) ^ (θ₂ / 2) :=
      Real.rpow_le_rpow hJ1.le h2u (by linarith)
    have h2 : (2 * u) ^ (θ₂ / 2) ≤ 2 * u ^ (θ₂ / 2) := by
      rw [Real.mul_rpow (by norm_num) hu0.le]
      have : (2 : ℝ) ^ (θ₂ / 2) ≤ 2 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hP.hθ1, hθ])
      rw [Real.rpow_one] at this
      exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hu0.le _)
    have hT : u ^ θ₂ ≤ 1 * Tsz P := by
      have hk1 : (1 : ℝ) ≤ P.k := by exact_mod_cast hP.hk
      have h0 : 0 ≤ u ^ θ₂ := Real.rpow_nonneg hu0.le _
      unfold Tsz
      rw [hθ]
      nlinarith
    have hlogJ : Real.log ((JJ P : ℝ) + 1) ≤ 1 * Tsz P := by
      have e : ((JJ P : ℝ) + 1) ^ (θ₂ / 2) / (θ₂ / 2) ≤ (4 / θ₂) * u ^ (θ₂ / 2) := by
        rw [div_le_iff₀ (by linarith)]
        have : (4 / θ₂) * u ^ (θ₂ / 2) * (θ₂ / 2) = 2 * u ^ (θ₂ / 2) := by
          field_simp; ring
        rw [this]
        linarith
      linarith
    calc (JJ P : ℝ) + 1 = Real.exp (Real.log ((JJ P : ℝ) + 1)) := (Real.exp_log hJ1).symm
      _ ≤ Real.exp (1 * Tsz P) := Real.exp_le_exp.mpr hlogJ
  have hW : WtB P ≤ Lam P := (size_Wt P hP hJT).trans hLam
  have hX : XB P ≤ Lam P := (size_XB P hP).trans hLam
  have hNm : NminB P ≤ Lam P := (size_Nmin P hP).trans hLam
  have hG : ((GamNZ P).card : ℝ) ≤ Lam P := by
    have h1 : ((GamNZ P).card : ℝ) ≤
        (((Gn P + 1) * (8 * P.D * P.Y * Kst P ^ (2 * RR P)) : ℕ) : ℝ) := by
      exact_mod_cast card_GamNZ_le P hP
    exact h1.trans ((size_Gam P hP).trans hLam)
  have hSB : ((8 * P.D * P.Y * (4 * P.Y) ^ (2 * RR P) : ℕ) : ℝ) ≤ Lam P :=
    (size_Sg P hP).trans hLam
  -- the final numeric inequality
  have hϱ0 : 0 ≤ ϱ := by linarith
  have hfin := final_core c₀ C₀ E ϱ σ (P.H : ℝ) u (RR P : ℝ) hc₀ hC₀ hE hϱ0 hϱ1' hHpos rfl
    hu1.le (by
      have := mul_le_mul_of_nonneg_left g4 hc₀.le
      have e : c₀ * (64 / c₀ * u ^ σ) = 64 * u ^ σ := by field_simp
      rw [e] at this
      linarith)
    (by
      have := mul_le_mul_of_nonneg_left g5 (by positivity : (0 : ℝ) ≤ c₀ / 32)
      have e : c₀ / 32 * (32 / c₀ * (2 * E * (2 / (1 - ϱ))) * u ^ (ϱ + (1 - ϱ) / 2)) =
          2 * E * (2 / (1 - ϱ)) * u ^ (ϱ + (1 - ϱ) / 2) := by field_simp
      rw [e] at this
      linarith)
    (by
      have := mul_le_mul_of_nonneg_left g6 (by positivity : (0 : ℝ) ≤ c₀ / 32)
      have e : c₀ / 32 * (32 / c₀ * Real.log (15 + 9 * C₀)) = Real.log (15 + 9 * C₀) := by
        field_simp
      rw [e] at this
      linarith)
    (Nat.cast_nonneg _) (by rw [← hϱ]; exact RR_le P hP)
  have hΛe : Lam P = Real.exp (u ^ σ) := by unfold Lam; rw [hsig]
  rw [← hΛe] at hfin
  obtain ⟨hΛN, hΛS, hfin⟩ := hfin
  have hΛ0 : 0 ≤ Lam P := (Real.exp_pos _).le
  have hN1 : 1 ≤ ⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hHpos _)))
  have hErr0 : 0 ≤ 15 * Lam P / (⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) +
      ((⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀)) := by
    have h1 : 0 ≤ (P.H : ℝ) ^ (-c₀) := Real.rpow_nonneg hHpos.le _
    positivity
  have hterm : ∀ γ ∈ GamNZ P, ‖wt P γ‖ * |((cnt P γ : ℕ) : ℝ) / (Areal P * (P.N₀ : ℝ)) -
      6 / Real.pi ^ 2 * ChowlaMT.rho γ * (MeasureTheory.volume (Region P γ ∩ bigBox)).toReal| ≤
      Lam P * (15 * Lam P / (⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) +
        ((⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀))) := by
    intro γ hγNZ
    have hγ : γ ∈ Gam P := by unfold GamNZ at hγNZ; exact (Finset.mem_filter.mp hγNZ).1
    have hwt : ‖wt P γ‖ ≤ Lam P := (norm_wt_le P hP hV hγ).trans hW
    have hSg : (Sg γ : ℝ) ≤ Lam P := by
      have := Sg_le_walk P hγ
      exact (by exact_mod_cast this : (Sg γ : ℝ) ≤ _).trans hSB
    have hκ := kappa_bounds γ
    have hHE : 0 ≤ (P.H : ℝ) ^ (-c₀) := Real.rpow_nonneg hHpos.le _
    have hgrid := grid_transfer (Xg P γ) (phi P) (Areal P * (P.N₀ : ℝ))
      (6 / Real.pi ^ 2 * ChowlaMT.rho γ)
      (C₀ * (Sg γ : ℝ) ^ 5 * (P.H : ℝ) ^ (-c₀)) (Areal_N₀_pos P hP) hκ.1 (by positivity)
      (hHc P hP hPδ hHc' γ hγ (hSg.trans hΛS)) (Region P γ) (Region_measurable P γ)
      ⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ hN1
    have hmix := mixed_Region_le P hP hγ ⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ (hNm.trans hΛN)
    have hEE : C₀ * (Sg γ : ℝ) ^ 5 * (P.H : ℝ) ^ (-c₀) ≤ C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀) := by
      have h5 : (Sg γ : ℝ) ^ 5 ≤ Lam P ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hSg 5
      have := mul_le_mul_of_nonneg_left h5 hC₀.le
      exact mul_le_mul_of_nonneg_right this hHE
    have hcomb := combine_bound (6 / Real.pi ^ 2 * ChowlaMT.rho γ)
      ((mixedCells ⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ (Region P γ)).card : ℝ) (XB P)
      (C₀ * (Sg γ : ℝ) ^ 5 * (P.H : ℝ) ^ (-c₀)) (C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀)) (Lam P)
      ⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ hN1 hκ.1 hκ.2 (Nat.cast_nonneg _) hmix hX (by positivity) hEE
    rw [cnt_eq_inter P hP γ]
    exact mul_le_mul hwt (hgrid.trans hcomb) (abs_nonneg _) hΛ0
  -- only the loops of GamNZ contribute
  have hzero : ∑ γ ∈ GamNZ P, ‖wt P γ‖ * |((cnt P γ : ℕ) : ℝ) / (Areal P * (P.N₀ : ℝ)) -
      6 / Real.pi ^ 2 * ChowlaMT.rho γ * (MeasureTheory.volume (Region P γ ∩ bigBox)).toReal| =
      ∑ γ ∈ Gam P, ‖wt P γ‖ * |((cnt P γ : ℕ) : ℝ) / (Areal P * (P.N₀ : ℝ)) -
      6 / Real.pi ^ 2 * ChowlaMT.rho γ * (MeasureTheory.volume (Region P γ ∩ bigBox)).toReal| := by
    unfold GamNZ
    refine Finset.sum_filter_of_ne fun γ _ hne => ⟨?_, ?_⟩
    · intro h0
      apply hne
      rw [h0, norm_zero, zero_mul]
    · by_contra hemp
      apply hne
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hc : cnt P γ = 0 := by
        rw [cnt_eq_inter P hP γ]
        simp [hemp]
      rw [hc, hemp]
      simp
  refine (error_decomp P hP).trans ?_
  rw [← hzero]
  calc
    _ ≤ ∑ γ ∈ GamNZ P, Lam P * (15 * Lam P / (⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀))) :=
        Finset.sum_le_sum hterm
    _ = ((GamNZ P).card : ℝ) * (Lam P * (15 * Lam P / (⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Lam P * (Lam P * (15 * Lam P / (⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀)))) :=
        mul_le_mul_of_nonneg_right hG (mul_nonneg hΛ0 hErr0)
    _ = Lam P * Lam P * (15 * Lam P / (⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈(P.H : ℝ) ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₀ * Lam P ^ 5 * (P.H : ℝ) ^ (-c₀))) := by
        ring
    _ ≤ (Lg P) ^ (-(2 * (RR P : ℝ)) * E) := hfin
    _ = 1 * (Lg P) ^ (-(2 * (RR P : ℝ)) * E) := (one_mul _).symm

end KcThm26.MT

/-! ## M3. The block statement -/

theorem KcThm26.minTransfer_of_fiber : KcThm26.FiberEquiStmt → KcThm26.MinTransferStmt := by
  intro hF
  unfold KcThm26.MinTransferStmt
  intro θ₂ ζ ι ϱ hθ0 hθ1 _ _ hι hϱι hϱ1 A₀ hA₀ k hk E hE η ψ hη hψ
  refine ⟨2, fun B₀ hB₀ _ δ hδ0 hδ1 => ?_⟩
  obtain ⟨C, hC, H₀, hH₀, hmain⟩ :=
    KcThm26.MT.main_def hF θ₂ ι ϱ δ k E hθ0 hι hϱι hϱ1 hδ0 hδ1 hk hE
  refine ⟨C, hC, H₀, hH₀, ?_⟩
  intro N hN lam hfam L J R P V_i V isProdCard M₁ M₂ Y D hM hN' hMN hY1 hHYMN hAY hD1 _ hDhi
  have hN4 : 4 ≤ N := le_trans hH₀ hN
  have hlam1 : 2 * Real.log (Real.log (N : ℝ)) ≤ lam 1 := by
    have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    have hL1 : 1 ≤ Real.log (N : ℝ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hll : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hL1
    have := hfam.1
    nlinarith
  exact hmain ⟨θ₂, ι, ϱ, δ, A₀, k, η, ψ, N, lam, M₁, M₂, Y, D⟩ rfl rfl rfl rfl rfl
    ⟨hθ0, hθ1, hι, hϱι, hϱ1, hδ0, hδ1, hA₀, hk, hη.2.2, hψ.2.2.2.2, hψ.2.2.1, hN4, hlam1,
      hfam.2.1, hfam.2.2, hM, hN', hMN, hY1, hHYMN, hAY, hD1, hDhi⟩ hN

end
