import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Unl
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Bridge
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Num
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Final
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Sharp.Defs
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.KPure
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.RawOff
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.SharpPath

/-!
# Sharp model contraction (`SharpMinContrShiftStmt2`) on `SMP` for `h = fun _ => 1`

Assembles the sharp Appendix C raw off-diagonal bound (`Contr.KPure` + `Contr.RawOff`),
the shifted unlinked diagonal bound (`MinContr.Unl.unlinked_mainS`), and the major-arc
Schur bound (`MinContr.Num.maj_numS`) on `KcThm26.CM.KSC.SMP` (`hw = fun _ => 1`),
eliminating the `+ ϱ` loss in `ι * k > 2 * t` for all `k ≥ 7` and `2 ≤ t`.
-/

namespace Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr

open Classical Finset Filter KcShiftTII KcThm26.CM KcThm26.CM.KSC ChowlaRMC ChowlaRUON
open Conjectures.Goldbach.KcOmegaShift2ExpJ60.Sharp
open Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Pure
open Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.KPure

noncomputable section

local instance (P : KcThm26.CM.KSC.SMP) (q : P.primes) : Fact q.val.Prime := P.primeFact q

/-- Sharp model contraction statement for `h = fun _ => 1`, `7 ≤ k`, `3 ≤ t`, `ι * k > 2 * t`. -/
def SharpMinContrShiftStmt2 : Prop :=
  ∀ (θ₂ ζ ι ϱ : ℝ), MinorParamHyp θ₂ ζ ι ϱ →
  ∀ (E₀ t A₀ B₀ : ℝ) (k : ℕ), 0 < E₀ → E₀ < t → 3 ≤ t → t + 1 ≤ A₀ → 7 ≤ k → ι * (k : ℝ) > 2 * t →
    400 * (k : ℝ) + 20 * (ι * (k : ℝ) / 2) + 300 ≤ B₀ →
    5 * (2 * (ι * (k : ℝ) / 2 + 2) + 2 * (1 + 3 * A₀ + 2 * (k : ℝ)) + 5) + 10 ≤ B₀ →
    10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2) ≤ B₀ →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ lam : ℕ → ℝ, Family x k lam B₀ θ₂ →
  ∀ M₁ M₂ Y D : ℕ, MinorRanges x δ N k lam (Jpar x ι) M₁ M₂ Y D →
  ∀ Wbox : ℤ, 0 ≤ Wbox → Wbox ≤ Wpar (Rpar x ϱ) D Y + 20 →
  ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
    ‖sharpMR x N k lam η ψ A₀ (fun _ => 1) (Jpar x ι) (Rpar x ϱ) D Y M₁ M₂ Wbox s t₀ r‖ ≤
      C' * Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * E₀)

private lemma rawH_one (ψ : ℝ → ℝ) (Y : ℕ) : rawH (fun _ => 1) ψ Y = rawKernel ψ Y := by
  funext u a b; simp [rawH]

private lemma majH_one (ψ : ℝ → ℝ) (lev : ℝ) (Y : ℕ) :
    majH (fun _ => 1) ψ lev Y = majorKernel ψ lev Y := by
  funext u a b; simp [majH]

private lemma weak_from_sharp_smp (P : SMP) (hY : 1 ≤ P.Y) (c : ℕ) (ρ : ℝ)
    (h : ∀ b ∈ P.divisors c, ∀ l ∈ Icc 1 ⌊(P.Y : ℝ) ^ (49 / 100 : ℝ)⌋₊,
      (P.Y : ℝ) ^ (-(51 / 100) : ℝ) < ChowlaRUON.distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * ρ)) :
    ∀ b ∈ P.divisors c, ∀ l ∈ Icc 1 ⌊(P.Y : ℝ) ^ (1 / 5 : ℝ)⌋₊,
      (P.Y : ℝ) ^ (-(7 : ℝ) / 10) < ChowlaRUON.distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * ρ) := by
  intro b hb l hl
  have hy : 1 ≤ (P.Y : ℝ) := by exact_mod_cast hY
  apply lt_of_le_of_lt
    (Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (-(7 : ℝ) / 10) ≤ -(51 / 100 : ℝ)))
  exact h b hb l (mem_Icc.mpr ⟨(mem_Icc.mp hl).1, (mem_Icc.mp hl).2.trans
    (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hy (by norm_num)))⟩)

private lemma raw_schur_absorb_sharp {k : ℕ} {L Ep Em A M U D C : ℝ} (hL : 1 ≤ L) (hE : Ep ≤ Em)
    (hA : A ≤ L ^ (-Em)) (hM : M ≤ L ^ (-(2 * Em + 2))) (hU : U ≤ L ^ (2 : ℝ))
    (hD : D ≤ 4 ^ k * C * L ^ (-Ep)) :
    A + 2 * (Real.sqrt M * Real.sqrt U) + 2 * D ≤ (3 + 2 * 4 ^ k * C) * L ^ (-Ep) := by
  have hp := zero_lt_one.trans_le hL
  have hr : Real.sqrt M * Real.sqrt U ≤ L ^ (-Em) := by
    calc _ ≤ Real.sqrt (L ^ (-(2 * Em + 2))) * Real.sqrt (L ^ (2 : ℝ)) :=
          mul_le_mul (Real.sqrt_le_sqrt hM) (Real.sqrt_le_sqrt hU)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
         _ = L ^ (-(2 * Em + 2) * (1 / 2) + 2 * (1 / 2)) := by
           rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le,
             ← Real.rpow_add hp]
         _ = _ := by congr 1; ring
  have hz := Real.rpow_le_rpow_of_exponent_le hL (show -Em ≤ -Ep by linarith)
  linarith only [hA, hr, hD, hz]

private lemma sharpMoment_eq_sharpMR {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (η ψ : ℝ → ℝ) (A₀ ι ϱ : ℝ) (M₁ M₂ Y D : ℕ) (Wbox : ℤ) (s t₀ r : ℝ)
    (hY1 : 1 ≤ Y) (hg : GoodScaleS x N k lam)
    (hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (KcShiftTII.markSet x N k lam i) (KcShiftTII.markSet x N k lam j)) :
    sharpMR x N k lam η ψ A₀ (fun _ => 1) (Jpar x ι) (Rpar x ϱ) D Y M₁ M₂ Wbox s t₀ r =
      sharpMoment (mkP x N k lam η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r (fun _ => 1))
        (2 * Rpar x ϱ) := by
  set P := mkP x N k lam η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r (fun _ => 1) with hP
  have hAY : KcShiftTII.AY x N k lam Y = P.active := AY_eqS hg hdisj Y
  have hVV : KcShiftTII.Vmass x N k lam = VV lam (Hx x N) (Finset.range k) := (VV_eqS hg).symm
  have hκ : KcShiftTII.kappaJ x N k lam (Jpar x ι) = P.κ := by
    simp only [KcShiftTII.kappaJ, SMP.κ]; rw [hVV]; rfl
  have hZ : ∀ U : Finset (Fin k),
      (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (KcShiftTII.isProdOn x N k lam U) =
        P.productsOn (U.map Fin.valEmbedding) := fun U => productsOn_eqS hg U
  have hgood : ∀ cc ρ, sharpGoodState x N k lam D Y cc ρ ↔
      P.good cc ρ ∧
        (∀ b ∈ P.divisors cc, ∀ l ∈ Icc 1 ⌊(P.Y : ℝ) ^ (49 / 100 : ℝ)⌋₊,
          (P.Y : ℝ) ^ (-(51 / 100) : ℝ) < ChowlaRUON.distInt ((l : ℝ) * ((cc / b : ℕ) : ℝ) * ρ)) := by
    intro cc ρ
    simp only [sharpGoodState, SMP.good]
    rw [hAY]
    simp only [neg_div]
    refine (and_congr Iff.rfl ?_).trans (show (_ ∧ _) ↔ (_ ∧ _) ∧ _ from
      ⟨fun h => ⟨⟨by simpa only [neg_div] using weak_from_sharp_smp P hY1 cc ρ h.1, h.2⟩, h.1⟩,
        fun h => ⟨h.2, h.1.2⟩⟩)
    refine Iff.trans ?_ (forall_fin_subsetsS _)
    refine forall_congr' (fun I => forall_congr' (fun hI => ?_))
    have hmax := max'_map_valS I hI hI.map
    have hlamI : lam ((I.max' hI : ℕ) + 1) = P.logScale ((I.max' hI : Fin k) : ℕ) :=
      (hg.1 _ (I.max' hI).2).symm
    have hsd : P.Jp \ I.map Fin.valEmbedding = (Finset.univ \ I).map Fin.valEmbedding :=
      (sdiff_mapS I).symm
    have hVo : VV P.lam P.H ((Finset.univ \ I).map Fin.valEmbedding) =
        ∏ i ∈ Finset.univ \ I, ∑ p ∈ KcShiftTII.markSet x N k lam i, (1 : ℝ) / (p : ℝ) :=
      VV_mapS hg _
    have her : (I.map Fin.valEmbedding).erase ((I.max' hI : Fin k) : ℕ) =
        (I.erase (I.max' hI)).map Fin.valEmbedding := (erase_mapS I _).symm
    rw [hmax, hsd, hVo, ← hlamI]
    apply iff_of_eq
    congr 2
    rw [hZ, hZ]
    ext T
    simp only [Finset.mem_filter]
    refine and_congr_right (fun _ => ?_)
    rw [SMP.exceptional, her, ← hlamI]
    exact Iff.rfl
  have hC : (Finset.Icc 1 (8 * D * Y)).filter
      (KcShiftTII.isProdCard x N k lam (Jpar x ι + 1)) = P.cset := by
    ext cc
    simp only [SMP.cset, Finset.mem_filter]
    exact and_congr_right (fun _ => prodCard_iffS hg _ cc)
  have hstates : sharpRelStates x N k lam (Jpar x ι) D Y M₁ M₂ Wbox s t₀ r =
      sharpStates P := by
    unfold sharpRelStates sharpStates SMP.states sharpVertex
    rw [hC]
    ext u
    simp only [Finset.mem_filter, Finset.mem_product]
    have hw : ((u.1.1 ∈ Finset.Icc (-Wbox) Wbox ∧ u.1.2 ∈ Finset.Icc (-Wbox) Wbox) ∧
        Int.gcd u.1.1 u.1.2 = 1 ∧
        1 ≤ s * ((u.1.1 : ℝ) + r * (u.1.2 : ℝ)) ∧ s * ((u.1.1 : ℝ) + r * (u.1.2 : ℝ)) ≤ 16 ∧
        1 ≤ t₀ * ((u.1.1 : ℝ) + r * (u.1.2 : ℝ)) -
          ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (u.1.2 : ℝ) ∧
        t₀ * ((u.1.1 : ℝ) + r * (u.1.2 : ℝ)) -
          ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (u.1.2 : ℝ) ≤ 2) ↔
        u.1 ∈ P.wbox := by
      change _ ↔ u.1 ∈ wsetS N D Y M₁ M₂ Wbox s t₀ r
      unfold wsetS
      simp only [Finset.mem_filter, Finset.mem_product]
    rw [hgood u.2 (rRel u.1 r)]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨⟨hw.mp ⟨h1, h2⟩, h3⟩, h4.1⟩, h4.2⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have h1' := hw.mpr h1
      exact ⟨⟨⟨h1'.1, h1'.2⟩, h2⟩, h3, h4⟩
  unfold sharpMR sharpMoment
  apply Finset.sum_congr
  · ext γ
    rw [Finset.mem_filter, Finset.mem_filter, hstates]
    refine and_congr_right (fun _ => ?_)
    simp only [KcShiftTII.validLoop, SMP.allowed, hAY]
    have hzero : (⟨0, Nat.succ_pos _⟩ : Fin (2 * Rpar x ϱ + 1)) = 0 := Fin.ext (by simp)
    rw [hzero]
    exact Iff.rfl
  intro γ _
  rw [hκ]
  apply congrArg (fun a : ℂ => (P.κ : ℂ) *
    (∏ p ∈ ChowlaRMC.pathPrimes γ, ((1 : ℝ) : ℂ) / ((p : ℂ) + 1)) * a)
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [SMP.edge, hVV]
  rfl

/-- Core contraction step for an abstract `P : SMP` with `P.hw = fun _ => 1`.
Keeping `P` abstract prevents `mkP` unfolding during Schur/matrix/iteration typechecking. -/
private lemma sharp_core (P : SMP) (k : ℕ)
    (L θ₂ ι ϱ t A₀ Eker Ep Em Mk Cu Cp Craw Kmaj Kraw_const : ℝ)
    (hL1 : 1 ≤ L) (hθ0 : 0 < θ₂) (ht2 : 3 ≤ t)
    (hEp_def : Ep = ι * (k : ℝ) / 2) (hEm_def : Em = Ep + 1)
    (hEp_gt_t : t < Ep) (hEp_gt2 : 2 < Ep) (hA0_nonneg : 0 ≤ A₀)
    (hMk_lo : 400 * (k : ℝ) + 20 * Ep + 298 ≤ Mk)
    (hMk_pure : 400 * (k : ℝ) + 201 ≤ Mk)
    (hB_maj : 6 * A₀ + 2 * (k : ℝ) - (Mk - 1) / 5 ≤ -2 * t)
    (hCu : 0 < Cu) (hCraw_def : Craw = 3 + 2 * (4 : ℝ) ^ k * Cp)
    (hKmaj_pos : 0 < Kmaj) (hKmaj_def : Kmaj = 16 * 10 ^ 14 * (180 : ℝ) ^ k)
    (hKraw_def : Kraw_const = 60 ^ k * (2 : ℝ) ^ k * (3 ^ k * (10 ^ 14 * 30 ^ k * 2)))
    (hKraw : Kraw_const ≤ L) (h180 : 35 * (180 : ℝ) ^ k ≤ L) (h100 : 100 * (2 : ℝ) ^ k ≤ L)
    (hCu_bd : 30 * Cu ≤ L ^ ((A₀ - θ₂) - Eker))
    (hCraw_bd : 3 * Craw ≤ L ^ (Ep - Eker))
    (hKmaj_bd : 12 * Kmaj ≤ L ^ (t - Eker))
    (hms1 : 2 * (k : ℝ) * L ^ ϱ + 1 ≤ L)
    (hP_k : P.k = k) (hP_Jp : P.Jp = Finset.range k) (hP_H : 4 ≤ P.H)
    (hP_sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (hP_hw : P.hw = fun _ => 1) (hP_level : P.level = L ^ A₀)
    (hY1 : 1 ≤ P.Y) (hYH : 4 * P.Y ≤ P.H) (h40_fs : 40 ≤ P.firstScale)
    (hfsMk : Mk * Real.log L ≤ P.firstScale)
    (hYlow : L ^ Mk ≤ (P.Y : ℝ)) (hlogY : Real.log (P.Y : ℝ) ≤ 4 * L ^ θ₂)
    (hR_le : (P.R : ℝ) ≤ L ^ ϱ) (hR0 : 0 < P.R)
    (hm_le : ((P.k * (2 * P.R) : ℕ) : ℝ) ≤ L)
    (hJlow : L ^ ι ≤ (P.Jn : ℝ) + 1) (hLev1 : 1 ≤ P.level)
    (hY_neg10 : (P.Y : ℝ) ^ (-(1 : ℝ) / 10) ≤ L ^ (-A₀))
    (hV : 0 < VV P.lam P.H P.Jp) (hJp_ne : P.Jp.Nonempty)
    (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j)
    (hη01 : ∀ y, 0 ≤ P.η y ∧ P.η y ≤ 1)
    (hψ01 : ∀ y, 0 ≤ P.ψ y ∧ P.ψ y ≤ 1)
    (hψ_even : Function.Even P.ψ) (hψ0 : ∀ t : ℝ, 5 ≤ |t| → P.ψ t = 0)
    (hdiag_raw : weightedBound P.weight (P.diagMatrix (P.k * (2 * P.R)))
      (Cu * (1 / P.level + (P.Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (P.Y : ℝ) + 1)))
    (hbound_pure : ∀ z : P.Space → P.Space → ℂ, (∀ i j, ‖z i j‖ ≤ 1) →
      weightedBound P.weight (store P (P.k * (2 * P.R)) (sharpSource P) z)
        (Cp * L ^ (-((k : ℝ) * ι / 2)))) :
    ‖sharpMoment P (2 * P.R)‖ ≤ L ^ (-(2 * (P.R : ℝ)) * Eker) := by
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hP_hh : ∀ a : ℕ, ‖P.hw a‖ ≤ 1 := fun a => by rw [hP_hw]; simp
  set m : ℕ := P.k * (2 * P.R) with hm_def
  -- Piece 1: Diagonal bound
  have hdiag : weightedBound P.weight (restrictKernel (sharpSource P) (P.diagMatrix m))
      (L ^ (-Eker) / 3) := by
    refine restrict_weightedBound _ _ P.weight_nonneg _ (by positivity)
      (P.weighted_bound_mono _ hdiag_raw ?_)
    have hlogY1 : Real.log (P.Y : ℝ) + 1 ≤ 5 * L ^ θ₂ := by
      have h1 : 1 ≤ L ^ θ₂ := Real.one_le_rpow hL1 hθ0.le
      linarith only [hlogY, h1]
    have hinv : 1 / P.level = L ^ (-A₀) := by
      rw [hP_level, Real.rpow_neg hLpos.le, one_div]
    have hA_step : 10 * Cu * L ^ (-(A₀ - θ₂)) ≤ L ^ (-Eker) / 3 := by
      calc 10 * Cu * L ^ (-(A₀ - θ₂))
          = (30 * Cu / 3) * L ^ (-(A₀ - θ₂)) := by ring
        _ ≤ (L ^ ((A₀ - θ₂) - Eker) / 3) * L ^ (-(A₀ - θ₂)) := by
            have := div_le_div_of_nonneg_right hCu_bd (by norm_num : (0 : ℝ) ≤ 3)
            exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hLpos.le _)
        _ = (L ^ ((A₀ - θ₂) - Eker) * L ^ (-(A₀ - θ₂))) / 3 := by ring
        _ = L ^ (-Eker) / 3 := by rw [← Real.rpow_add hLpos]; congr 2; ring
    calc Cu * (1 / P.level + (P.Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (P.Y : ℝ) + 1)
        ≤ Cu * (L ^ (-A₀) + L ^ (-A₀)) * (5 * L ^ θ₂) := by
          rw [hinv]
          apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hY_neg10]) hCu.le) hlogY1
          · linarith only [Real.log_nonneg (by exact_mod_cast hY1 : (1 : ℝ) ≤ (P.Y : ℝ))]
          · positivity
      _ = 10 * Cu * (L ^ (-A₀) * L ^ θ₂) := by ring
      _ = 10 * Cu * L ^ (-(A₀ - θ₂)) := by rw [← Real.rpow_add hLpos]; congr 2; ring
      _ ≤ L ^ (-Eker) / 3 := hA_step
  -- Piece 2: Raw off-diagonal bound
  have hmk : ((m : ℝ) + 1) ^ P.k ≤ (2 : ℝ) ^ k * L ^ (k : ℝ) := by
    rw [hP_k]
    calc ((m : ℝ) + 1) ^ k ≤ (2 * L) ^ k := pow_le_pow_left₀ (by positivity) (by linarith only [hm_le, hL1]) k
      _ = (2 : ℝ) ^ k * L ^ k := mul_pow _ _ _
      _ = _ := by rw [Real.rpow_natCast]
  have hslot : L ^ (2 * Ep) ≤ (P.slotNumber : ℝ) := by
    rw [SMP.slotNumber, hP_k, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    calc L ^ (2 * Ep) = (L ^ ι) ^ k := by
          rw [← Real.rpow_natCast (L ^ ι), ← Real.rpow_mul hLpos.le]
          congr 1; rw [hEp_def]; ring
      _ ≤ ((P.Jn : ℝ) + 1) ^ k := pow_le_pow_left₀ (by positivity) hJlow k
  have hms : (m : ℝ) / (P.slotNumber : ℝ) ≤ L ^ (-(Em + 1)) := by
    calc (m : ℝ) / (P.slotNumber : ℝ) ≤ L / L ^ (2 * Ep) :=
          div_le_div₀ hLpos.le hm_le (by positivity) hslot
      _ = L ^ (1 - 2 * Ep) := by rw [Real.rpow_sub hLpos, Real.rpow_one]
      _ ≤ L ^ (-(Em + 1)) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hEm_def, ht2, hEp_gt_t])
  have hexp_fs4 : Real.exp (-P.firstScale / 4) ≤ L ^ (-(Mk / 4)) := by
    rw [Real.rpow_def_of_pos hLpos]; exact Real.exp_le_exp.mpr (by linarith only [hfsMk])
  have htail : 100 * ((m : ℝ) + 1) ^ P.k * Real.exp (-P.firstScale / 4) ≤ L ^ (-(Em + 1)) := by
    calc _ ≤ 100 * ((2 : ℝ) ^ k * L ^ (k : ℝ)) * L ^ (-(Mk / 4)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmk (by norm_num)) hexp_fs4 (Real.exp_pos _).le (by positivity)
      _ = (100 * (2 : ℝ) ^ k) * (L ^ (k : ℝ) * L ^ (-(Mk / 4))) := by ring
      _ ≤ L * (L ^ (k : ℝ) * L ^ (-(Mk / 4))) := mul_le_mul_of_nonneg_right h100 (by positivity)
      _ = L ^ (1 + (k : ℝ) + -(Mk / 4)) := by
          conv_lhs => lhs; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
      _ ≤ L ^ (-(Em + 1)) := Real.rpow_le_rpow_of_exponent_le hL1
          (by linarith only [hEm_def, hMk_lo, Nat.cast_nonneg (α := ℝ) k, hEp_gt2])
  have hsave : P.rawSaving m ≤ 2 * L ^ (-(Em + 1)) := by
    unfold SMP.rawSaving; linarith only [hms, htail]
  have hneg : L ^ (-(Em + 1)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith only [hEm_def, hEp_gt2])
  have hA_row : activeRowBound P m ≤ L ^ (-Em) := by
    unfold activeRowBound; rw [hP_k]
    have h2 : 2 * (180 : ℝ) ^ k ≤ L := by linarith only [h180, (by positivity : (0 : ℝ) ≤ (180 : ℝ) ^ k)]
    calc (180 : ℝ) ^ k * P.rawSaving m ≤ (180 : ℝ) ^ k * (2 * L ^ (-(Em + 1))) :=
          mul_le_mul_of_nonneg_left hsave (by positivity)
      _ = (2 * (180 : ℝ) ^ k) * L ^ (-(Em + 1)) := by ring
      _ ≤ L * L ^ (-(Em + 1)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = L ^ (1 + -(Em + 1)) := by
          conv_lhs => lhs; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hLpos]
      _ = L ^ (-Em) := by congr 1; ring
  have hry : (P.Y : ℝ) ^ (-(1 : ℝ) / 5) ≤ L ^ (-(Mk / 5)) := by
    calc (P.Y : ℝ) ^ (-(1 : ℝ) / 5) ≤ (L ^ Mk) ^ (-(1 : ℝ) / 5) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLpos _) hYlow (by norm_num)
      _ = L ^ (Mk * (-(1 : ℝ) / 5)) := (Real.rpow_mul hLpos.le _ _).symm
      _ = L ^ (-(Mk / 5)) := by congr 1; ring
  have hre : Real.exp (-P.firstScale) ≤ L ^ (-(Mk / 5)) := by
    have hs1 : Real.exp (-P.firstScale) ≤ L ^ (-Mk) := by
      rw [Real.rpow_def_of_pos hLpos]; exact Real.exp_le_exp.mpr (by linarith only [hfsMk])
    exact hs1.trans (Real.rpow_le_rpow_of_exponent_le hL1
      (by linarith only [hMk_pure, Nat.cast_nonneg (α := ℝ) k]))
  have hM_row : mixedRowBound P m ≤ L ^ (-(2 * Em + 2)) := by
    unfold mixedRowBound mixedSaving
    have hs1 : Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5) ≤ 2 * L ^ (-(Mk / 5)) := by
      linarith only [hry, hre]
    rw [hP_k] at hmk ⊢
    calc 60 ^ k * (((m : ℝ) + 1) ^ k * (3 ^ k * (10 ^ 14 * 30 ^ k *
            (Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 / 5) : ℝ)))))
        ≤ 60 ^ k * (((2 : ℝ) ^ k * L ^ (k : ℝ)) * (3 ^ k * (10 ^ 14 * 30 ^ k *
            (2 * L ^ (-(Mk / 5)))))) := by
          have : (-(1 / 5) : ℝ) = -(1 : ℝ) / 5 := by ring
          rw [this]; gcongr
      _ = Kraw_const * (L ^ (k : ℝ) * L ^ (-(Mk / 5))) := by rw [hKraw_def]; ring
      _ ≤ L * (L ^ (k : ℝ) * L ^ (-(Mk / 5))) := mul_le_mul_of_nonneg_right hKraw (by positivity)
      _ = L ^ (1 + (k : ℝ) + -(Mk / 5)) := by
          conv_lhs => lhs; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
      _ ≤ L ^ (-(2 * Em + 2)) := Real.rpow_le_rpow_of_exponent_le hL1
          (by linarith only [hEm_def, hMk_lo, Nat.cast_nonneg (α := ℝ) k, hEp_gt2])
  have hU_row : allRowBound P m ≤ L ^ (2 : ℝ) := by
    unfold allRowBound; rw [hP_k]
    have hr : P.rawSaving m ≤ 33 := by linarith only [hsave, hneg]
    rw [max_eq_left hr]
    calc (180 : ℝ) ^ k * 33 ≤ L := by linarith only [h180, (by positivity : (0 : ℝ) ≤ (180 : ℝ) ^ k)]
      _ ≤ L ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith only [hL1]
  have hraw_off0 := raw_off_bound P m (sharpSource P) (fun _ _ h => h) hP_H hP_sc hJp_ne
    hη01 hψ01 hψ_even hYH h40_fs hv hP_hw hbound_pure
  have hraw_off : weightedBound P.weight
      (restrictKernel (sharpSource P) (P.offMatrix (rawKernel P.ψ P.Y) m))
      (L ^ (-Eker) / 3) := by
    refine P.weighted_bound_mono _ hraw_off0 ?_
    have h1 := raw_schur_absorb_sharp (k := k) (Ep := Ep) (Em := Em)
      (D := (4 : ℝ) ^ #P.Jp * (Cp * L ^ (-((k : ℝ) * ι / 2)))) (C := Cp) hL1
      (by linarith only [hEm_def]) hA_row hM_row hU_row
      (by
        rw [hP_Jp, Finset.card_range]
        change (4 : ℝ) ^ k * (Cp * L ^ (-((k : ℝ) * ι / 2))) ≤ 4 ^ k * Cp * L ^ (-Ep)
        rw [hEp_def, mul_comm (k : ℝ) ι]; exact le_of_eq (by ring))
    refine h1.trans ?_
    rw [← hCraw_def]
    calc Craw * L ^ (-Ep) = (3 * Craw / 3) * L ^ (-Ep) := by ring
      _ ≤ (L ^ (Ep - Eker) / 3) * L ^ (-Ep) := by
          have := div_le_div_of_nonneg_right hCraw_bd (by norm_num : (0 : ℝ) ≤ 3)
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hLpos.le _)
      _ = (L ^ (Ep - Eker) * L ^ (-Ep)) / 3 := by ring
      _ = L ^ (-Eker) / 3 := by rw [← Real.rpow_add hLpos]; congr 2; ring
  -- Piece 3: Major off-diagonal bound
  let Qm : ℝ := Kmaj * P.level ^ 3 * ((m : ℝ) + 1) ^ P.k
  have hQm0 : 0 ≤ Qm := by dsimp [Qm]; positivity
  have hMs0 : 0 ≤ P.majorSaving := by unfold SMP.majorSaving; positivity
  have hmaj_ker : majH P.hw P.ψ P.level P.Y = majorKernel P.ψ P.level P.Y := by
    rw [hP_hw]; exact majH_one P.ψ P.level P.Y
  have hmaj0 := P.off_schur (major_symmetry hψ_even P.level P.Y) m hP_H
    (R := Qm * P.majorSaving) (C := Qm) (mul_nonneg hQm0 hMs0) hQm0
    (fun x => by
      have h := P.major_rows m x hP_H hP_sc hη01 hψ01 hYH hLev1 hv Finset.Nonempty _ hMs0
        (Or.inr ⟨fun _ h => h, le_rfl⟩) hP_hh hψ0
      simpa only [hmaj_ker, Qm, hKmaj_def, hP_k] using h)
    (fun x => by
      have hall := P.major_rows m x hP_H hP_sc hη01 hψ01 hYH hLev1 hv
        (fun _ => True) 1 zero_le_one (Or.inl le_rfl) hP_hh hψ0
      rw [mul_one, hmaj_ker] at hall
      refine le_trans ?_ (by simpa only [Qm, hKmaj_def, hP_k] using hall)
      apply Finset.sum_le_sum
      intro y _
      split
      · exact le_rfl
      · rename_i hf; exact (hf trivial).elim)
  have hmaj_prod : (Qm * P.majorSaving) * Qm ≤ (L ^ (-Eker) / 6) ^ 2 := by
    have hY_Mk1 : L ^ (Mk - 1) ≤ (P.Y : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [])).trans hYlow
    have hmaj_num := maj_numS (L := L) (Y := (P.Y : ℝ)) (fs := P.firstScale) (A := A₀)
      (B := Mk) (t := t) (K2 := Kmaj) (ms := (m : ℝ)) (k := k)
      hL1 hKmaj_pos.le hA0_nonneg (Nat.cast_nonneg m)
      (by
        have hmeq : (m : ℝ) = 2 * (k : ℝ) * (P.R : ℝ) := by rw [hm_def, hP_k]; push_cast; ring
        have h1 : (m : ℝ) ≤ 2 * (k : ℝ) * L ^ ϱ := by
          rw [hmeq]; exact mul_le_mul_of_nonneg_left hR_le (by positivity)
        linarith only [h1, hms1])
      hfsMk hY_Mk1 hB_maj (by linarith only [hMk_pure, Nat.cast_nonneg (α := ℝ) k])
    have hQm_eq : Qm = Kmaj * (L ^ A₀) ^ 3 * ((m : ℝ) + 1) ^ k := by
      dsimp [Qm]; rw [hP_k, hP_level]
    have hMs_eq : P.majorSaving = 2 * Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5) := by
      unfold SMP.majorSaving; congr 2
    have hLHS : (Qm * P.majorSaving) * Qm ≤ 3 * Kmaj ^ 2 * L ^ (-2 * t) := by
      rw [hQm_eq, hMs_eq]; exact hmaj_num
    refine hLHS.trans ?_
    have hKsq : 3 * Kmaj ^ 2 ≤ (L ^ (t - Eker) / 6) ^ 2 := by
      have h1 : 12 * Kmaj ≤ L ^ (t - Eker) := hKmaj_bd
      have h2 : 2 * Kmaj ≤ L ^ (t - Eker) / 6 := by linarith only [h1]
      have h3 : (2 * Kmaj) ^ 2 ≤ (L ^ (t - Eker) / 6) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
      nlinarith only [h3, sq_nonneg Kmaj]
    have hrhs : (L ^ (-Eker) / 6) ^ 2 = (L ^ (t - Eker) / 6) ^ 2 * L ^ (-2 * t) := by
      rw [div_pow, div_pow, mul_comm, ← mul_div_assoc]
      congr 1
      rw [sq, sq, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      congr 1; ring
    rw [hrhs]
    exact mul_le_mul_of_nonneg_right hKsq (Real.rpow_nonneg hLpos.le _)
  have hmaj_off : weightedBound P.weight
      (restrictKernel (sharpSource P) (P.offMatrix (majorKernel P.ψ P.level P.Y) m))
      (L ^ (-Eker) / 3) := by
    refine restrict_weightedBound _ _ P.weight_nonneg _ (by positivity)
      (P.weighted_bound_mono _ hmaj0 ?_)
    exact absorb_direct (mul_nonneg hQm0 hMs0) hQm0 (Real.rpow_nonneg hLpos.le _) hmaj_prod
  -- Combine all 3 pieces
  have hmat : restrictKernel (sharpSource P) (P.matrix m) = fun x y =>
      restrictKernel (sharpSource P) (P.diagMatrix m) x y +
      restrictKernel (sharpSource P) (P.offMatrix (rawKernel P.ψ P.Y) m) x y +
      -restrictKernel (sharpSource P) (P.offMatrix (majorKernel P.ψ P.level P.Y) m) x y := by
    have hraw_eq : rawH P.hw P.ψ P.Y = rawKernel P.ψ P.Y := by rw [hP_hw]; exact rawH_one P.ψ P.Y
    funext x y
    by_cases h : sharpSource P x ∧ sharpSource P y
    · simp only [restrictKernel, h, and_self, ↓reduceIte]
      by_cases hxy : x.2 = y.2
      · simp [SMP.diagMatrix, SMP.offMatrix, hxy]
      · have hsp := P.matrix_as_split m x y
        rw [hraw_eq, hmaj_ker] at hsp
        simpa only [SMP.diagMatrix, SMP.offMatrix, hxy, ↓reduceIte, zero_add, sub_eq_add_neg] using hsp
    · simp [restrictKernel, h]
  have hker_bd : weightedBound P.weight (restrictKernel (sharpSource P) (P.matrix m)) (L ^ (-Eker)) := by
    rw [hmat]
    have hs3 := bound_sum (bound_sum hdiag hraw_off) (bound_neg hmaj_off)
    exact P.weighted_bound_mono _ hs3 (by linarith only [])
  -- Iterate 2 * P.R times
  have hcard : P.Jp.card = P.k := by rw [hP_Jp, hP_k, Finset.card_range]
  have hκenergy := P.boundary_energy hP_H hcard hV
  rw [sharp_moment_pairing P hP_H hcard (2 * P.R) (by omega)]
  have hg_iter := ChowlaRMC.pairing_iterate_bound P.weight_nonneg
    (Real.rpow_nonneg hLpos.le (-Eker)) hker_bd P.boundary (2 * P.R)
  refine (hg_iter.trans (mul_le_mul_of_nonneg_left hκenergy (by positivity))).trans ?_
  rw [mul_one, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
  apply le_of_eq
  congr 1; push_cast; ring

set_option maxHeartbeats 4000000 in
theorem sharpMinContrShift2 : SharpMinContrShiftStmt2 := by
  intro θ₂ ζ ι ϱ hMP E₀ t A₀ B₀ k hE₀ hE₀t ht2 hA₀ hk7 hιk hB_mk1 hB_mk2 hB_ctr
    η ψ hη hψ δ hδ0 hδ1 N hN
  obtain ⟨hθ0, hθhalf, hθζ, hζ1, hι0, hθιϱ, hϱ1⟩ := hMP
  have hk1 : 1 ≤ k := by omega
  have hϱ0 : 0 < ϱ := by linarith
  have hι1 : ι ≤ 1 := by linarith
  have h1mϱ : 0 < 1 - ϱ := by linarith
  have h1mθ : 0 < 1 - θ₂ := by linarith
  set Ep : ℝ := ι * (k : ℝ) / 2 with hEp_def
  set Eker : ℝ := (E₀ + t) / 2 with hEker_def
  set Em : ℝ := Ep + 1 with hEm_def
  set Mk : ℝ := B₀ - 2 with hMk_def
  have hEp_gt_t : t < Ep := by linarith
  have hEker_gt : E₀ < Eker := by linarith
  have hEker_lt_t : Eker < t := by linarith
  have hEker_lt_Ep : Eker < Ep := by linarith
  have hEp_gt2 : 2 < Ep := by linarith
  have hA0_pos : 0 < A₀ := by linarith
  have hMk_lo : 400 * (k : ℝ) + 20 * Ep + 298 ≤ Mk := by linarith
  have hMk_pure : 400 * (k : ℝ) + 201 ≤ Mk := by
    have : (0 : ℝ) ≤ Ep := by linarith
    linarith
  have hB2 : 2 ≤ B₀ := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have : (0 : ℝ) ≤ Ep := by linarith
    linarith
  have hB0_pos : 0 < B₀ := by linarith
  obtain ⟨_, _, hη01⟩ := hη
  obtain ⟨hψ_sm, _, hψ0, hψ_even, hψ01⟩ := hψ
  -- 1. Unlinked constant from unlinked_mainS
  obtain ⟨Cu, hCu, hunl⟩ := unlinked_mainS (k := k) η hη01 ψ hψ_sm hψ0
  -- 2. Pure storage contraction constant from KPure.k_pure_contraction
  obtain ⟨Cp, hCp, hpure⟩ := k_pure_contraction (k := k) (Mk := Mk) (ι := ι) hk1 hMk_pure hι0 hι1
  set Craw : ℝ := 3 + 2 * (4 : ℝ) ^ k * Cp with hCraw_def
  have hCraw_pos : 0 < Craw := by positivity
  -- 3. Large-L threshold covering all 3 pieces + scale facts
  set Kraw_const : ℝ := 60 ^ k * (2 : ℝ) ^ k * (3 ^ k * (10 ^ 14 * 30 ^ k * 2))
  set Kmaj : ℝ := 16 * 10 ^ 14 * (180 : ℝ) ^ k
  have hKmaj_pos : 0 < Kmaj := by positivity
  have hA_gap : 0 < (A₀ - θ₂) - Eker := by linarith
  have hEp_gap : 0 < Ep - Eker := by linarith
  have ht_gap : 0 < t - Eker := by linarith
  have hL_ev : ∀ᶠ L : ℝ in Filter.atTop,
      Real.exp 20 ≤ L ∧
      (N.natAbs : ℝ) + 4 ≤ L ∧
      2 * (k : ℝ) ≤ L ^ (1 - ϱ) ∧
      8 ≤ L ^ (1 - θ₂) ∧
      Kraw_const ≤ L ∧
      35 * (180 : ℝ) ^ k ≤ L ∧
      100 * (2 : ℝ) ^ k ≤ L ∧
      1 ≤ Real.log L ∧
      30 * Cu ≤ L ^ ((A₀ - θ₂) - Eker) ∧
      3 * Craw ≤ L ^ (Ep - Eker) ∧
      12 * Kmaj ≤ L ^ (t - Eker) ∧
      2 * (k : ℝ) * L ^ ϱ + 1 ≤ L := by
    have h1 : ∀ᶠ L : ℝ in Filter.atTop, Real.exp 20 ≤ L := Filter.eventually_ge_atTop _
    have h2 : ∀ᶠ L : ℝ in Filter.atTop, (N.natAbs : ℝ) + 4 ≤ L := Filter.eventually_ge_atTop _
    have h3 : ∀ᶠ L : ℝ in Filter.atTop, 2 * (k : ℝ) ≤ L ^ (1 - ϱ) :=
      (tendsto_rpow_atTop h1mϱ).eventually_ge_atTop _
    have h4 : ∀ᶠ L : ℝ in Filter.atTop, 8 ≤ L ^ (1 - θ₂) :=
      (tendsto_rpow_atTop h1mθ).eventually_ge_atTop _
    have h5 : ∀ᶠ L : ℝ in Filter.atTop, Kraw_const ≤ L := Filter.eventually_ge_atTop _
    have h6 : ∀ᶠ L : ℝ in Filter.atTop, 35 * (180 : ℝ) ^ k ≤ L := Filter.eventually_ge_atTop _
    have h7 : ∀ᶠ L : ℝ in Filter.atTop, 100 * (2 : ℝ) ^ k ≤ L := Filter.eventually_ge_atTop _
    have h8 : ∀ᶠ L : ℝ in Filter.atTop, 1 ≤ Real.log L :=
      Real.tendsto_log_atTop.eventually_ge_atTop 1
    have h9 : ∀ᶠ L : ℝ in Filter.atTop, 30 * Cu ≤ L ^ ((A₀ - θ₂) - Eker) :=
      (tendsto_rpow_atTop hA_gap).eventually_ge_atTop _
    have h10 : ∀ᶠ L : ℝ in Filter.atTop, 3 * Craw ≤ L ^ (Ep - Eker) :=
      (tendsto_rpow_atTop hEp_gap).eventually_ge_atTop _
    have h11 : ∀ᶠ L : ℝ in Filter.atTop, 12 * Kmaj ≤ L ^ (t - Eker) :=
      (tendsto_rpow_atTop ht_gap).eventually_ge_atTop _
    have h12 : ∀ᶠ L : ℝ in Filter.atTop, 2 * (k : ℝ) * L ^ ϱ + 1 ≤ L := by
      filter_upwards [(tendsto_rpow_atTop h1mϱ).eventually_ge_atTop (4 * (k : ℝ)),
        Filter.eventually_ge_atTop (2 : ℝ)] with L hL1 hL2
      have hLp : 0 < L := by linarith
      have hsplit : L ^ (1 - ϱ) * L ^ ϱ = L := by rw [← Real.rpow_add hLp]; simp
      have h2k : 2 * (k : ℝ) * L ^ ϱ ≤ L / 2 := by
        have := mul_le_mul_of_nonneg_right hL1 (Real.rpow_nonneg hLp.le ϱ)
        linarith
      linarith
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] with L
      a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
  -- Combine with hpure
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp (hL_ev.and hpure)
  refine ⟨1, one_pos, max 3 (Real.exp (max L₀ 1)), le_max_left _ _, ?_⟩
  intro x hx lam hFam M₁ M₂ Y D hMR Wbox hW0 hWle s hs t₀ ht₀ r hr
  have hx3 : 3 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := by linarith
  set L : ℝ := Real.log x with hL_def
  have hL_ge : max L₀ 1 ≤ L := by
    rw [hL_def, Real.le_log_iff_exp_le hxpos]
    exact (le_max_right _ _).trans hx
  obtain ⟨⟨hL20, hLN, hLϱ, hLθ, hKraw, h180, h100, hlogL, hCu_bd, hCraw_bd, hKmaj_bd, hms1⟩,
    hpure_L⟩ := hL₀ L ((le_max_left _ _).trans hL_ge)
  have hLbig : (1296 : ℝ) ≤ L := le_trans (by
    have h1 := Real.exp_one_gt_d9
    have h2 : (2 : ℝ) ^ 20 ≤ Real.exp 20 := by
      have : Real.exp 20 = (Real.exp 1) ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      exact pow_le_pow_left₀ (by norm_num) (by linarith) 20
    norm_num at h2; linarith) hL20
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL2 : 2 ≤ L := by linarith
  obtain ⟨hM1, hM2, hX34, hXx, hY1, hAYne, hD1, hDlo, hDhi⟩ := hMR
  -- Basic family & mark facts
  have hlam1_ge40 : 40 ≤ lam 1 := by
    have hF1 := hFam.1
    have hB40 : 40 ≤ B₀ := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hEp0 : (0 : ℝ) ≤ Ep := by linarith only [hEp_gt2]
      linarith only [hB_mk1, hk0, hEp0]
    nlinarith only [hF1, hB40, hlogL]
  have hlam1_pos : 0 < lam 1 := by linarith
  obtain ⟨hmono, hseven, hsumlam⟩ := fam_facts hk1 hlam1_ge40 hFam.2.2
  have hlamk_le : lam k ≤ L ^ θ₂ := hFam.2.1
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet x N k lam i) (markSet x N k lam j) := by
    have key : ∀ i j : Fin k, (i : ℕ) < j → ∀ p,
        p ∈ markSet x N k lam i → p ∉ markSet x N k lam j := by
      intro i j hlt p hi hj
      rw [mem_markSetS] at hi hj
      have h7 := hseven ((i : ℕ) + 1) ((j : ℕ) + 1) (by omega) (by omega) (by omega)
      have hp := hmono ((i : ℕ) + 1) (by omega) (by omega)
      have : Real.exp (2 * lam ((i : ℕ) + 1)) ≤ Real.exp (lam ((j : ℕ) + 1)) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith [hi.2.2.2, hj.2.2.1]
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact key i j hlt p hi hj
    · exact key j i hgt p hj hi
  have hxL : Real.exp L = x := Real.exp_log hxpos
  have hfl : 5 * x - 1 ≤ (Nat.floor (5 * x) : ℝ) := by
    have := Nat.lt_floor_add_one (5 * x); linarith
  have hMx4 : 4 * x ≤ (Mx x N : ℝ) := by
    unfold Mx; push_cast
    have := (Nat.cast_nonneg (α := ℝ) N.natAbs)
    linarith
  have hHx4 : 4 ≤ Hx x N := by
    have h1 : (4 : ℝ) ≤ (Mx x N : ℝ) := by linarith
    exact (by exact_mod_cast h1 : 4 ≤ Mx x N).trans (Mx_le_Hx x N)
  have hθsplit : L ^ (1 - θ₂) * L ^ θ₂ = L := by rw [← Real.rpow_add hLpos]; simp
  have h8θ : 8 * L ^ θ₂ ≤ L := by
    calc 8 * L ^ θ₂ ≤ L ^ (1 - θ₂) * L ^ θ₂ := mul_le_mul_of_nonneg_right hLθ (by positivity)
      _ = L := hθsplit
  have hg_sc : GoodScaleS x N k lam := by
    refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
    · unfold sc
      rw [ite_eq_left]
      intro i hi
      have h7' := hseven (i + 1) (j + 1) (by omega) (by omega) (by omega)
      have hp := hmono (i + 1) (by omega) (by omega)
      linarith
    · have := hmono (j + 1) (by omega) (by omega); linarith
    · calc Real.exp (2 * ∑ j ∈ Finset.range k, lam (j + 1)) ≤ Real.exp L :=
            Real.exp_le_exp.mpr (by linarith)
        _ = x := hxL
        _ ≤ (Mx x N : ℝ) := by linarith
  -- Prime mass lower bound Vj ≥ 1/30
  have hv : ∀ j ∈ Finset.range k, (1 : ℝ) / 30 ≤ Vj lam (Hx x N) j := by
    intro j hj
    have hjk := Finset.mem_range.mp hj
    have hT : 40 ≤ lam (j + 1) := le_trans hlam1_ge40 (hmono (j + 1) (by omega) (by omega))
    have hfull := VJ_sum_inv_primes_exp_interval_ge hT
    have hsub : (Finset.Icc 1 ⌊Real.exp (2 * lam (j + 1))⌋₊).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (lam (j + 1)) < (p : ℝ)) ⊆ Pj lam (Hx x N) j := by
      intro p hp
      obtain ⟨hpI, hpr, hlo⟩ := Finset.mem_filter.mp hp
      have hple : (p : ℝ) ≤ Real.exp (2 * lam (j + 1)) :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp hpI).2) (Nat.floor_le (Real.exp_pos _).le)
      have hpM : (p : ℝ) ≤ Mx x N := hple.trans (exp_two_le hg_sc hjk)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpI).1, ?_⟩,
        hpr, not_dvd_Hx hg_sc hjk hpr hlo, ?_, ?_⟩
      · exact (show p ≤ Mx x N by exact_mod_cast hpM).trans (Mx_le_Hx x N)
      · rw [hg_sc.1 j hjk]; exact hlo
      · rw [hg_sc.1 j hjk]; exact hple
    calc (1 : ℝ) / 30 ≤ 1 / 24 := by norm_num
      _ ≤ _ := hfull
      _ ≤ Vj lam (Hx x N) j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  -- Construct SMP instance P with hw = fun _ => 1
  set P : SMP := mkP x N k lam η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r (fun _ => 1) with hP_def
  have hP_hw : P.hw = fun _ => 1 := rfl
  have hP_hh : ∀ a, ‖P.hw a‖ ≤ 1 := fun _ => by simp [P, mkP]
  have hP_k : P.k = k := rfl
  have hP_Jp : P.Jp = Finset.range k := rfl
  have hP_H : 4 ≤ P.H := hHx4
  have hP_sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r :=
    ⟨Finset.card_range k, hY1, hD1, hs, ht₀, hr⟩
  -- Scale bounds on Y, firstScale, R, J, m
  have hfs : lam 1 ≤ P.firstScale := by
    have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    unfold SMP.firstScale
    change (if h : (Finset.range k).Nonempty then _ else _) ≥ _
    rw [dite_eq_left hne]
    apply Finset.le_inf'
    intro j hj
    have hjk := Finset.mem_range.mp hj
    show lam 1 ≤ sc lam j
    rw [hg_sc.1 j hjk]
    exact hmono (j + 1) (by omega) (by omega)
  have hfsB : B₀ * Real.log L ≤ P.firstScale := hFam.1.trans hfs
  have hfsMk : Mk * Real.log L ≤ P.firstScale :=
    (mul_le_mul_of_nonneg_right (by linarith : Mk ≤ B₀) (Real.log_nonneg hL1)).trans hfsB
  have h40_fs : 40 ≤ P.firstScale := hlam1_ge40.trans hfs
  have hsep : ∀ j < k - 1, 7 * P.logScale j ≤ P.logScale (j + 1) := by
    intro j hj
    change 7 * sc lam j ≤ sc lam (j + 1)
    rw [hg_sc.1 j (by omega), hg_sc.1 (j + 1) (by omega)]
    exact hFam.2.2 _ (by omega) (by omega)
  obtain ⟨a₀, ha₀⟩ := hAYne
  unfold KcShiftTII.AY at ha₀
  have haY := Finset.mem_filter.mp ha₀
  have haIcc := Finset.mem_Icc.mp haY.1
  obtain ⟨f, hf, hfa⟩ := (inA_iff_prodS hdisj a₀).mp haY.2
  have hfm := fun i => mem_markSetS.mp (hf i)
  have hYlow : L ^ Mk ≤ (Y : ℝ) := by
    have hk0' : 0 < k := by omega
    have hdvd : f ⟨0, hk0'⟩ ∣ a₀ := by
      rw [hfa]; exact Finset.dvd_prod_of_mem f (Finset.mem_univ _)
    have hapos : 0 < a₀ := by
      rw [hfa]; exact Finset.prod_pos (fun i _ => (hfm i).2.1.pos)
    have hle : (f ⟨0, hk0'⟩ : ℝ) ≤ a₀ := by exact_mod_cast Nat.le_of_dvd hapos hdvd
    have h1 : Real.exp (lam 1) < (a₀ : ℝ) := lt_of_lt_of_le (by simpa using (hfm ⟨0, hk0'⟩).2.2.1) hle
    have h2 : (a₀ : ℝ) ≤ 4 * (Y : ℝ) := by exact_mod_cast haIcc.2
    have h3 : L ^ B₀ ≤ Real.exp (lam 1) := by
      rw [Real.rpow_def_of_pos hLpos]
      exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact hFam.1)
    have h4 : L ^ B₀ = L ^ Mk * L ^ (2 : ℝ) := by
      rw [← Real.rpow_add hLpos]; congr 1; linarith
    have hL2sq : (4 : ℝ) ≤ L ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith only [hL2]
    have h5 : 4 * L ^ Mk ≤ L ^ B₀ := by
      rw [h4, mul_comm 4 (L ^ Mk)]; exact mul_le_mul_of_nonneg_left hL2sq (Real.rpow_nonneg hLpos.le _)
    linarith
  have hYlarge : L ^ Mk ≤ 4 * (P.Y : ℝ) := by
    change L ^ Mk ≤ 4 * (Y : ℝ); linarith
  have hYup : (Y : ℝ) ≤ Real.exp (4 * L ^ θ₂) := by
    have hYa : (Y : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast haIcc.1
    have ha_exp : (a₀ : ℝ) ≤ Real.exp (2 * ∑ j ∈ Finset.range k, lam (j + 1)) := by
      rw [hfa]
      push_cast
      calc (∏ i : Fin k, (f i : ℝ))
          ≤ ∏ i : Fin k, Real.exp (2 * lam ((i : ℕ) + 1)) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
              (fun i _ => (hfm i).2.2.2)
        _ = Real.exp (∑ i : Fin k, 2 * lam ((i : ℕ) + 1)) := (Real.exp_sum _ _).symm
        _ = Real.exp (2 * ∑ j ∈ Finset.range k, lam (j + 1)) := by
            rw [Fin.sum_univ_eq_sum_range (fun j => 2 * lam (j + 1)), ← Finset.mul_sum]
    calc (Y : ℝ) ≤ (a₀ : ℝ) := hYa
      _ ≤ Real.exp (2 * ∑ j ∈ Finset.range k, lam (j + 1)) := ha_exp
      _ ≤ Real.exp (4 * L ^ θ₂) := Real.exp_le_exp.mpr (by linarith)
  have hlogY : Real.log (P.Y : ℝ) ≤ 4 * L ^ θ₂ := by
    change Real.log (Y : ℝ) ≤ 4 * L ^ θ₂
    have hh := Real.log_le_log (by exact_mod_cast hY1 : 0 < (Y : ℝ)) hYup
    rwa [Real.log_exp] at hh
  have hYH : 4 * P.Y ≤ P.H := by
    change 4 * Y ≤ Hx x N
    have hYx : (Y : ℝ) ≤ x := by
      calc (Y : ℝ) ≤ Real.exp (4 * L ^ θ₂) := hYup
        _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
        _ = x := hxL
    have : ((4 * Y : ℕ) : ℝ) ≤ (Mx x N : ℝ) := by push_cast; linarith
    exact (by exact_mod_cast this : 4 * Y ≤ Mx x N).trans (Mx_le_Hx x N)
  set R := P.R with hR_def
  set m : ℕ := P.k * (2 * R) with hm_def
  have hR_le : (R : ℝ) ≤ L ^ ϱ := R_leS hL1 hϱ0.le
  have hm_le : (m : ℝ) ≤ L := by
    have hsplitϱ : L ^ (1 - ϱ) * L ^ ϱ = L := by rw [← Real.rpow_add hLpos]; simp
    have hmeq : (m : ℝ) = 2 * (k : ℝ) * (R : ℝ) := by
      rw [hm_def, hP_k]; push_cast; ring
    rw [hmeq]
    calc 2 * (k : ℝ) * (R : ℝ) ≤ 2 * (k : ℝ) * L ^ ϱ :=
          mul_le_mul_of_nonneg_left hR_le (by positivity)
      _ ≤ L ^ (1 - ϱ) * L ^ ϱ := mul_le_mul_of_nonneg_right hLϱ (by positivity)
      _ = L := hsplitϱ
  have hJlow : L ^ ι ≤ (P.Jn : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hJhigh : (P.Jn : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg hLpos.le _)
  -- ===== PIECE 1: Unlinked diagonal bound =====
  have hA0_nonneg : 0 ≤ A₀ := hA0_pos.le
  have hLev1 : 1 ≤ P.level := by
    change 1 ≤ L ^ A₀; exact Real.one_le_rpow hL1 hA0_nonneg
  have hMk_ge_10A : 10 * A₀ + 2 ≤ Mk := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith [hB_ctr]
  have hY_ge_2Lev : 2 * P.level ≤ (P.Y : ℝ) := by
    change 2 * L ^ A₀ ≤ (Y : ℝ)
    calc 2 * L ^ A₀ ≤ L ^ (1 : ℝ) * L ^ A₀ := by rw [Real.rpow_one]; gcongr
      _ = L ^ (1 + A₀) := (Real.rpow_add hLpos _ _).symm
      _ ≤ L ^ Mk := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ ≤ (Y : ℝ) := hYlow
  have hY_neg10 : (P.Y : ℝ) ^ (-(1 : ℝ) / 10) ≤ L ^ (-A₀) := by
    have hY10 : L ^ (10 * A₀) ≤ (P.Y : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)).trans hYlow
    calc (P.Y : ℝ) ^ (-(1 : ℝ) / 10) ≤ (L ^ (10 * A₀)) ^ (-(1 : ℝ) / 10) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLpos _) hY10 (by norm_num)
      _ = L ^ ((10 * A₀) * (-(1 : ℝ) / 10)) := (Real.rpow_mul hLpos.le _ _).symm
      _ = L ^ (-A₀) := by congr 1; ring
  have hV : 0 < VV P.lam P.H P.Jp :=
    Finset.prod_pos fun j hj => lt_of_lt_of_le (by norm_num) (hv j hj)
  have hdiag_raw : weightedBound P.weight (P.diagMatrix m)
      (Cu * (1 / P.level + (P.Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (P.Y : ℝ) + 1)) := by
    refine P.global_unlinked_bound m hP_H hD1 (Finset.card_range k) hV ?_ ?_
    · have h1 := Real.log_nonneg (by exact_mod_cast hY1 : (1 : ℝ) ≤ (P.Y : ℝ))
      have h2 := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (P.Y : ℝ)) (-(1 : ℝ) / 10)
      have h3 : 0 ≤ 1 / P.level := by positivity
      positivity
    · intro d _ hd2 hd3 v hv'
      exact hunl P.lam P.H hP_H P.Jp (Finset.card_range k) hv P.wbox P.s P.r
        (fun w hw => ⟨P.wprim w hw, P.wtau w hw⟩) hs P.Y P.D d P.level hY1 hLev1 hY_ge_2Lev
        hD1 hd2 hd3 v hv' P.hw hP_hh
  have hbound_pure := hpure_L P m hP_H hYH hD1 (lt_of_lt_of_le zero_lt_one hs.1)
    hP_k hP_Jp hsep hYlarge hfsMk hm_le hJhigh hJlow hη01 hψ01 hψ_even hv
  have hJp_ne : P.Jp.Nonempty := hP_Jp ▸ ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hRn : 0 < P.R := Nat.one_le_two_pow
  have hB_maj : 6 * A₀ + 2 * (k : ℝ) - (Mk - 1) / 5 ≤ -2 * t := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : 5 * (2 * (Ep + 2) + 2 * (1 + 3 * A₀ + 2 * (k : ℝ)) + 5) + 10 ≤ B₀ := hB_mk2
    linarith only [h1, hMk_def, hEp_gt_t, hk0, hA0_pos]
  have hcore := sharp_core P k L θ₂ ι ϱ t A₀ Eker Ep Em Mk Cu Cp Craw Kmaj Kraw_const
    hL1 hθ0 ht2 hEp_def hEm_def hEp_gt_t hEp_gt2 hA0_nonneg hMk_lo hMk_pure hB_maj
    hCu hCraw_def hKmaj_pos rfl rfl hKraw h180 h100 hCu_bd hCraw_bd hKmaj_bd hms1
    hP_k hP_Jp hP_H hP_sc hP_hw rfl hY1 hYH h40_fs hfsMk hYlow hlogY hR_le hRn hm_le hJlow
    hLev1 hY_neg10 hV hJp_ne hv hη01 hψ01 hψ_even hψ0 hdiag_raw (fun z hz => (hbound_pure z hz).1)
  have hmom := sharpMoment_eq_sharpMR η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r hY1 hg_sc hdisj
  rw [one_mul, hmom]
  refine hcore.trans ?_
  apply Real.rpow_le_rpow_of_exponent_le hL1
  have hReq : P.R = Rpar x ϱ := rfl
  rw [hReq]
  nlinarith only [Nat.cast_nonneg (α := ℝ) (Rpar x ϱ), hEker_gt]

end

end Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr
