import Conjectures.Goldbach.KcTargetThm113Powers.PureGram
import Conjectures.Goldbach.KcTargetThm113Powers.AppendixCRawOff
import Conjectures.Goldbach.KcTargetThm113Powers.SharpPath
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2MinorContr
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2Assembly

namespace GoldbachCor110

open Classical Finset Filter KcThm26 ChowlaRMC ChowlaRUON GoldbachAppendixC GoldbachAppendixC.Pure
open KcThm26.CM (VV Vj ScaleConditions)
noncomputable section

local instance (P : KcThm26.CM.MomentParams) (q : P.primes) : Fact q.val.Prime := P.primeFact q

set_option maxHeartbeats 1800000 in
theorem unlinked_main_unif {A₀ : ℝ} (_hA₀ : 0 < A₀) (k : ℕ)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η : ℝ → ℝ), (∀ u, 0 ≤ η u ∧ η u ≤ 1) →
      ∀ (lam : ℕ → ℝ) (H : ℕ), 4 ≤ H → ∀ Jp : Finset ℕ, Jp.card = k →
      (∀ j ∈ Jp, (1 : ℝ) / 30 ≤ Vj lam H j) →
      ∀ M N₀ Y D : ℕ, 1 ≤ Y → 1 ≤ LL H ^ A₀ → 2 * LL H ^ A₀ ≤ (Y : ℝ) → 1 ≤ D →
      ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ : ℝ, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ∀ d : ℕ, D ≤ d → ∀ v : ℤ × ℤ, Int.gcd v.1 v.2 = 1 →
        ∀ g₁ g₂ : (ℤ × ℤ) × ℕ → ℂ,
          ‖∑ u ∈ Wgood H M N₀ Y D d s t₀ r v ×ˢ KcThm26.CM.Ad lam H Jp Y d,
              ∑ u' ∈ (Wgood H M N₀ Y D d s t₀ r v ×ˢ KcThm26.CM.Ad lam H Jp Y d).filter
                (fun u' => Nat.Coprime u.2 u'.2),
              star (g₁ u) * g₂ u' *
                ((η ((u'.2 : ℝ) / (Y : ℝ)) * η ((u.2 : ℝ) / (Y : ℝ)) *
                  Real.sqrt (KcThm26.CM.mwt lam H Jp u'.2 * KcThm26.CM.mwt lam H Jp u.2)) : ℂ) *
                Hrel ψ (LL H ^ A₀) Y ((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ)) u'.2 u.2‖ ≤
            C * (LL H ^ (-A₀) + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1) *
              Real.sqrt (∑ u ∈ Wgood H M N₀ Y D d s t₀ r v ×ˢ KcThm26.CM.Ad lam H Jp Y d, ‖g₁ u‖ ^ 2) *
              Real.sqrt (∑ u' ∈ Wgood H M N₀ Y D d s t₀ r v ×ˢ KcThm26.CM.Ad lam H Jp Y d,
                ‖g₂ u'‖ ^ 2) := by
  obtain ⟨Kψ, hKψ0, hKψ⟩ := psi_fourier_exists ψ hψ hψ0
  refine ⟨2 ^ k * 30 ^ k * 230 * 10 ^ 12 * Kψ,
    mul_pos (mul_pos (mul_pos (mul_pos (pow_pos two_pos k) (pow_pos (by norm_num) k))
      (by norm_num)) (by norm_num)) hKψ0, ?_⟩
  intro η hη01 lam H hH4 Jp hcard hv M N₀ Y D hY hP1 hPY' hD s hs t₀ r hr d hDd v hv' g₁ g₂
  simp only [ChowlaRUON.Hrel_eq]
  have hYr : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hYpos : (0 : ℝ) < (Y : ℝ) := by linarith
  have hL0 : 0 ≤ LL H := by
    unfold LL
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))
  have hPpos : 0 < LL H ^ A₀ := by linarith
  have hAf : ∀ a ∈ KcThm26.CM.Ad lam H Jp Y d, a ≠ 0 ∧ (a.divisors.card : ℝ) ≤ 2 ^ k ∧
      0 ≤ KcThm26.CM.mwt lam H Jp a ∧ KcThm26.CM.mwt lam H Jp a ≤ 30 ^ k / (Y : ℝ) := fun a ha =>
    KcThm26.CM.Ad_facts hH4 hcard hv hY a ha
  have hy : 0 ≤ (Y : ℝ) ^ (-(1 : ℝ) / 10) := Real.rpow_nonneg hYpos.le _
  have hl : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hYr
  have hinvP : 0 < 1 / LL H ^ A₀ := one_div_pos.mpr hPpos
  have hN0 : 0 ≤ Kψ * (230 * 10 ^ 12 * (Y : ℝ) * (1 / LL H ^ A₀ + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
      (Real.log (Y : ℝ) + 1)) :=
    mul_nonneg hKψ0.le (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
  have hθ : ∀ θ ∈ marc (LL H ^ A₀) (Y : ℝ), OpBound (Wgood H M N₀ Y D d s t₀ r v)
      (fun w w' => ((ψ ((((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
        eZ θ ((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)))
      (Kψ * (230 * 10 ^ 12 * (Y : ℝ) * (1 / LL H ^ A₀ + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
        (Real.log (Y : ℝ) + 1))) := fun θ hθ =>
    W_theta_operator_bound ψ hKψ0 hKψ (H := H) (M := M) (N₀ := N₀) (t₀ := t₀)
      hY hP1 hPY' hD hDd hs hr hv' θ hθ
  have hω : ∀ a ∈ KcThm26.CM.Ad lam H Jp Y d, ∀ a' ∈ KcThm26.CM.Ad lam H Jp Y d,
      ((η ((a' : ℝ) / (Y : ℝ)) * η ((a : ℝ) / (Y : ℝ)) *
        Real.sqrt (KcThm26.CM.mwt lam H Jp a' * KcThm26.CM.mwt lam H Jp a)) : ℂ) =
        (((η ((a' : ℝ) / (Y : ℝ)) * Real.sqrt (KcThm26.CM.mwt lam H Jp a')) *
          (η ((a : ℝ) / (Y : ℝ)) * Real.sqrt (KcThm26.CM.mwt lam H Jp a)) : ℝ) : ℂ) := by
    intro a _ha a' ha'
    rw [Real.sqrt_mul (hAf a' ha').2.2.1]
    push_cast
    ring
  have hc : ∀ a ∈ KcThm26.CM.Ad lam H Jp Y d,
      (η ((a : ℝ) / (Y : ℝ)) * Real.sqrt (KcThm26.CM.mwt lam H Jp a)) ^ 2 ≤ 30 ^ k / (Y : ℝ) := by
    intro a ha
    have h1 := hAf a ha
    have hη := hη01 ((a : ℝ) / (Y : ℝ))
    rw [mul_pow, Real.sq_sqrt h1.2.2.1]
    have hη2 : η ((a : ℝ) / (Y : ℝ)) ^ 2 ≤ 1 := by nlinarith [hη.1, hη.2]
    nlinarith [mul_le_mul_of_nonneg_right hη2 h1.2.2.1, h1.2.2.2]
  have hfull : ∀ g₁ g₂ : (ℤ × ℤ) × ℕ → ℂ,
      ‖∑ u ∈ Wgood H M N₀ Y D d s t₀ r v ×ˢ KcThm26.CM.Ad lam H Jp Y d,
          ∑ u' ∈ Wgood H M N₀ Y D d s t₀ r v ×ˢ KcThm26.CM.Ad lam H Jp Y d,
          star (g₁ u) * g₂ u' *
            ((η ((u'.2 : ℝ) / (Y : ℝ)) * η ((u.2 : ℝ) / (Y : ℝ)) *
              Real.sqrt (KcThm26.CM.mwt lam H Jp u'.2 * KcThm26.CM.mwt lam H Jp u.2)) : ℂ) *
            (((ψ ((((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
              ∫ θ in marc (LL H ^ A₀) (Y : ℝ),
                eZ θ ((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ) - (u.2 : ℤ) + (u'.2 : ℤ)))‖ ≤
        Kψ * (230 * 10 ^ 12 * (Y : ℝ) * (1 / LL H ^ A₀ + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
          (Real.log (Y : ℝ) + 1)) * (30 ^ k / (Y : ℝ)) *
          Real.sqrt (∑ u ∈ Wgood H M N₀ Y D d s t₀ r v ×ˢ KcThm26.CM.Ad lam H Jp Y d, ‖g₁ u‖ ^ 2) *
          Real.sqrt (∑ u ∈ Wgood H M N₀ Y D d s t₀ r v ×ˢ KcThm26.CM.Ad lam H Jp Y d, ‖g₂ u‖ ^ 2) :=
    fun g₁ g₂ => theta_parseval_bound (Wgood H M N₀ Y D d s t₀ r v) (KcThm26.CM.Ad lam H Jp Y d)
      (fun a => η ((a : ℝ) / (Y : ℝ)) * Real.sqrt (KcThm26.CM.mwt lam H Jp a))
      (fun a' a => ((η ((a' : ℝ) / (Y : ℝ)) * η ((a : ℝ) / (Y : ℝ)) *
        Real.sqrt (KcThm26.CM.mwt lam H Jp a' * KcThm26.CM.mwt lam H Jp a)) : ℂ)) hω
      (fun w w' => ((ψ ((((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ))
      (fun w w' => (-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ))
      (marc (LL H ^ A₀) (Y : ℝ)) (marc_measurable _ _) (marc_subset _ _) _ (30 ^ k / (Y : ℝ))
      hN0 hc hθ g₁ g₂
  have hmob := coprime_filter_bound (Wgood H M N₀ Y D d s t₀ r v ×ˢ KcThm26.CM.Ad lam H Jp Y d)
    (fun u => u.2)
    (fun u u' => ((η ((u'.2 : ℝ) / (Y : ℝ)) * η ((u.2 : ℝ) / (Y : ℝ)) *
      Real.sqrt (KcThm26.CM.mwt lam H Jp u'.2 * KcThm26.CM.mwt lam H Jp u.2)) : ℂ))
    (fun u u' => ((ψ ((((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
      ∫ θ in marc (LL H ^ A₀) (Y : ℝ),
        eZ θ ((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ) - (u.2 : ℤ) + (u'.2 : ℤ)))
    (2 ^ k) _ (mul_nonneg hN0 (by positivity))
    (fun u hu => (hAf u.2 (Finset.mem_product.mp hu).2).1)
    (fun u hu => (hAf u.2 (Finset.mem_product.mp hu).2).2.1)
    hfull g₁ g₂
  have hPinv : LL H ^ (-A₀) = 1 / LL H ^ A₀ := by
    rw [Real.rpow_neg hL0, one_div]
  have hY0 : (Y : ℝ) ≠ 0 := hYpos.ne'
  have hconst : (2 : ℝ) ^ k * (Kψ * (230 * 10 ^ 12 * (Y : ℝ) *
      (1 / LL H ^ A₀ + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1)) * (30 ^ k / (Y : ℝ))) =
      2 ^ k * 30 ^ k * 230 * 10 ^ 12 * Kψ * (LL H ^ (-A₀) + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
        (Real.log (Y : ℝ) + 1) := by
    rw [hPinv, div_eq_mul_inv (30 ^ k : ℝ) (Y : ℝ)]
    have hYY : (Y : ℝ) * (Y : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hY0
    linear_combination (2 ^ k * Kψ * 230 * 10 ^ 12 * 30 ^ k *
      ((1 / LL H ^ A₀ + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1))) * hYY
  rw [hconst] at hmob
  exact hmob

private theorem unlinked_scale_unif {L Y : ℝ} (hL : 2 ≤ L) (hY : L ^ (2800 : ℝ) ≤ 4 * Y) :
    2 * L ^ (869 / 200 : ℝ) ≤ Y ∧ Y ^ (-(1 : ℝ) / 10) ≤ L ^ (-(869 / 200 : ℝ)) := by
  have hL1 : 1 ≤ L := by linarith
  have hpos : 0 < L := by linarith
  have hY44 : L ^ (44 : ℝ) ≤ Y := by
    have aux : 4 * L ^ (44 : ℝ) ≤ L ^ (2800 : ℝ) := calc
      4 * L ^ (44 : ℝ) ≤ L ^ (2 : ℝ) * L ^ (44 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Real.rpow_two]; nlinarith
      _ = L ^ (2 + 44 : ℝ) := (Real.rpow_add hpos _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    linarith
  refine ⟨?_, ?_⟩
  · calc
      2 * L ^ (869 / 200 : ℝ) ≤ L ^ 1 * L ^ (869 / 200 : ℝ) := by
        rw [pow_one]; gcongr
      _ = L ^ (1 + 869 / 200 : ℝ) := by rw [Real.rpow_add hpos, Real.rpow_one, pow_one]
      _ ≤ L ^ (44 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ ≤ _ := hY44
  · have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hpos 44) hY44
      (by norm_num : -(1 : ℝ) / 10 ≤ 0)
    rw [← Real.rpow_mul hpos.le] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))

set_option maxHeartbeats 1800000 in
theorem sharp_unlinked_seven_unif (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hsupp : ∀ u, 5 ≤ |u| → ψ u = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : KcThm26.CM.MomentParams),
      (∀ u, 0 ≤ P.η u ∧ P.η u ≤ 1) → P.ψ = ψ → P.k = 7 → P.A = (869 / 200 : ℝ) → 4 ≤ P.H →
      ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r →
      (∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) → 2 ≤ LL P.H →
      LL P.H ^ (2800 : ℝ) ≤ 4 * (P.Y : ℝ) →
      Real.log (P.Y : ℝ) ≤ 4 * LL P.H ^ (1 / 1000 : ℝ) →
      ∀ m, weightedBound P.weight (restrictKernel (sharpSource P) (P.diagMatrix m))
        (C * LL P.H ^ (-(769 / 200 : ℝ))) := by
  obtain ⟨C, hC, hbase⟩ := unlinked_main_unif (A₀ := 869 / 200) (by norm_num) 7 ψ hψ hsupp
  refine ⟨10 * C, by positivity, ?_⟩
  intro P hηP hψP hk hA hH sc hv hL hY hlog m
  let L := LL P.H
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  obtain ⟨hbig, hsmall⟩ := unlinked_scale_unif hL hY
  have hV : 0 < VV P.lam P.H P.Jp := Finset.prod_pos fun j hj => by linarith [hv j hj]
  have hn : 0 ≤ 10 * C * L ^ (-(769 / 200 : ℝ)) := by positivity
  refine restrict_weightedBound _ _ P.weight_nonneg _ hn ?_
  apply P.global_unlinked_bound m hH sc.dOne sc.card hV hn
  intro d _ hd _ v hv'
  have hyp := hbase P.η hηP P.lam P.H hH P.Jp (sc.card.trans hk) hv P.M P.N₀ P.Y P.D
    sc.yOne (Real.one_le_rpow hL1 (by norm_num)) hbig sc.dOne P.s sc.sRange P.t P.r
    sc.rRange d hd v hv'
  apply OpBound.mono (N := C * (L ^ (-(869 / 200 : ℝ)) + (P.Y : ℝ) ^ (-(1 : ℝ) / 10)) *
    (Real.log (P.Y : ℝ) + 1))
  · intro f g
    simpa only [KcThm26.CM.unlinkKernel, hA, hψP, ChowlaRMC.det, Finset.sum_filter, mul_ite,
      mul_zero, mul_assoc, neg_sub] using hyp f g
  · have hy1 : (1 : ℝ) ≤ P.Y := by exact_mod_cast sc.yOne
    have h1 := Real.one_le_rpow hL1 (by norm_num : 0 ≤ (1 / 1000 : ℝ))
    have hlog' : Real.log (P.Y : ℝ) + 1 ≤ 5 * L ^ (1 / 1000 : ℝ) := by
      change _ ≤ 5 * LL P.H ^ _; linarith
    calc
      _ ≤ C * (L ^ (-(869 / 200 : ℝ)) + L ^ (-(869 / 200 : ℝ))) * (5 * L ^ (1 / 1000 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsmall) hC.le) hlog'
          (by linarith [Real.log_nonneg hy1]) (by positivity)
      _ = 10 * C * L ^ (-(869 / 200 : ℝ) + 1 / 1000) := by rw [Real.rpow_add hLp]; ring
      _ ≤ 10 * C * L ^ (-(769 / 200 : ℝ)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)) (by positivity)

structure SevenModelDataUnif (L : ℝ) (P : KcThm26.CM.MomentParams) : Prop where
  logEq : L = ChowlaRUON.LL P.H
  marks : P.k = 7
  markRange : P.Jp = range 7
  window : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1
  cutoff : P.ψ = KcThm26.cutoff0
  arc : P.A = (869 / 200 : ℝ)
  hFour : 4 ≤ P.H
  scales : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r
  primeMass : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j
  yCap : 4 * P.Y ≤ P.H
  yLower : L ^ (2800 : ℝ) ≤ 4 * (P.Y : ℝ)
  logY : Real.log (P.Y : ℝ) ≤ 4 * L ^ (1 / 1000 : ℝ)
  firstLower : 2800 * Real.log L ≤ P.firstScale
  separation : ∀ j < 6, 7 * P.logScale j ≤ P.logScale (j + 1)
  jLow : L ^ (49 / 50 : ℝ) ≤ (P.Jn : ℝ) + 1
  jHigh : (P.Jn : ℝ) ≤ L ^ (49 / 50 : ℝ)
  memory : ((P.k * (2 * P.R) : ℕ) : ℝ) ≤ L
  rHigh : (P.R : ℝ) ≤ L ^ (99 / 100 : ℝ)
  rLow : L ^ (99 / 100 : ℝ) / 2 ≤ (P.R : ℝ)

theorem seven_raw_rows_budget_unif : ∀ᶠ L : ℝ in atTop, ∀ (P : KcThm26.CM.MomentParams),
    SevenModelDataUnif L P →
    let m := P.k * (2 * P.R)
    (180 : ℝ) ^ P.k * P.rawSaving m ≤ L ^ (-(4 : ℝ)) ∧
    (60 : ℝ) ^ P.k * (((m : ℝ) + 1) ^ P.k * (3 ^ P.k * ((10 : ℝ) ^ 14 * 30 ^ P.k *
      (Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5))))) ≤ L ^ (-(10 : ℝ)) ∧
    (180 : ℝ) ^ P.k * max 33 (P.rawSaving m) ≤ L ^ (2 : ℝ) := by
  let K : ℝ := 60 ^ 7 * 128 * (3 ^ 7 * (10 ^ 14 * 30 ^ 7 * 2))
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop (35 * (180 : ℝ) ^ 7),
    eventually_ge_atTop (12800 : ℝ)] with L hK hA hl
  intro P D m
  have hp : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have h4 : 4 ≤ L := by linarith
  have hm : (m : ℝ) ≤ L := D.memory
  have hm7 : ((m : ℝ) + 1) ^ P.k ≤ 128 * L ^ (7 : ℝ) := by
    rw [D.marks]
    calc _ ≤ (2 * L) ^ 7 := pow_le_pow_left₀ (by positivity) (by linarith) 7
         _ = _ := by rw [mul_pow]; norm_num
  have hslot : L ^ (343 / 50 : ℝ) ≤ (P.slotNumber : ℝ) := by
    rw [KcThm26.CM.MomentParams.slotNumber, D.marks, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    calc _ = (L ^ (49 / 50 : ℝ)) ^ 7 := by rw [← Real.rpow_natCast (L ^ (49 / 50 : ℝ)), ← Real.rpow_mul hp.le]; norm_num
         _ ≤ _ := pow_le_pow_left₀ (by positivity) D.jLow 7
  have hms : (m : ℝ) / (P.slotNumber : ℝ) ≤ L ^ (-(5 : ℝ)) := by
    calc _ ≤ L / L ^ (343 / 50 : ℝ) := div_le_div₀ hp.le hm (by positivity) hslot
         _ = L ^ (1 - 343 / 50 : ℝ) := by rw [Real.rpow_sub hp, Real.rpow_one]
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hexp : Real.exp (-P.firstScale / 4) ≤ L ^ (-(700 : ℝ)) := by
    rw [Real.rpow_def_of_pos hp]; exact Real.exp_le_exp.mpr (by linarith only [D.firstLower])
  have htail : 100 * ((m : ℝ) + 1) ^ P.k * Real.exp (-P.firstScale / 4) ≤ L ^ (-(5 : ℝ)) := by
    calc _ ≤ 100 * (128 * L ^ (7 : ℝ)) * L ^ (-(700 : ℝ)) := mul_le_mul (mul_le_mul_of_nonneg_left hm7 (by norm_num))
          hexp (Real.exp_pos _).le (by positivity)
         _ = 12800 * (L ^ (7 : ℝ) * L ^ (-(700 : ℝ))) := by ring
         _ ≤ L * (L ^ (7 : ℝ) * L ^ (-(700 : ℝ))) := mul_le_mul_of_nonneg_right hl (by positivity)
         _ ≤ _ := by
           conv_lhs => lhs; rw [← Real.rpow_one L]
           rw [← Real.rpow_add hp, ← Real.rpow_add hp]; exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hsave : P.rawSaving m ≤ 2 * L ^ (-(5 : ℝ)) := by
    unfold KcThm26.CM.MomentParams.rawSaving; linarith only [hms, htail]
  have hneg : L ^ (-(5 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have hy : L ^ (2799 : ℝ) ≤ (P.Y : ℝ) := by
    have hh := calc 4 * L ^ (2799 : ℝ) ≤ L * L ^ (2799 : ℝ) := mul_le_mul_of_nonneg_right h4 (by positivity)
                    _ = L ^ (2800 : ℝ) := by
                      conv_lhs => lhs; rw [← Real.rpow_one L]
                      rw [← Real.rpow_add hp]; norm_num
    linarith only [hh, D.yLower]
  have hry : (P.Y : ℝ) ^ (-(1 : ℝ) / 5) ≤ L ^ (-(550 : ℝ)) := by
    calc _ ≤ (L ^ (2799 : ℝ)) ^ (-(1 : ℝ) / 5) := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hp _) hy (by norm_num)
         _ ≤ _ := by rw [← Real.rpow_mul hp.le]; exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hre : Real.exp (-P.firstScale) ≤ L ^ (-(550 : ℝ)) := by
    have hs : Real.exp (-P.firstScale) ≤ L ^ (-2800 : ℝ) := by
      rw [Real.rpow_def_of_pos hp]; exact Real.exp_le_exp.mpr (by linarith only [D.firstLower])
    exact hs.trans (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
  refine ⟨?_, ?_, ?_⟩
  · rw [D.marks]
    calc _ ≤ 180 ^ 7 * (2 * L ^ (-(5 : ℝ))) := mul_le_mul_of_nonneg_left hsave (by positivity)
         _ = (2 * 180 ^ 7) * L ^ (-(5 : ℝ)) := by ring
         _ ≤ L * L ^ (-(5 : ℝ)) := mul_le_mul_of_nonneg_right (by linarith only [hA]) (by positivity)
         _ = _ := by
           conv_lhs => lhs; rw [← Real.rpow_one L]
           rw [← Real.rpow_add hp]; norm_num
  · have hs : Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5) ≤ 2 * L ^ (-(550 : ℝ)) := by linarith only [hry, hre]
    rw [D.marks] at hm7 ⊢
    calc _ ≤ 60 ^ 7 * ((128 * L ^ (7 : ℝ)) * (3 ^ 7 * (10 ^ 14 * 30 ^ 7 * (2 * L ^ (-(550 : ℝ)))))) := by gcongr
         _ = K * (L ^ (7 : ℝ) * L ^ (-(550 : ℝ))) := by dsimp [K]; ring
         _ ≤ L * (L ^ (7 : ℝ) * L ^ (-(550 : ℝ))) := mul_le_mul_of_nonneg_right hK (by positivity)
         _ ≤ _ := by
           conv_lhs => lhs; rw [← Real.rpow_one L]
           rw [← Real.rpow_add hp, ← Real.rpow_add hp]; exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  · rw [D.marks]
    have hr : P.rawSaving m ≤ 33 := by linarith only [hsave, hneg]
    rw [max_eq_left hr]
    calc (180 : ℝ) ^ 7 * 33 ≤ L := by linarith only [hA]
         _ ≤ _ := by rw [Real.rpow_two]; nlinarith

private theorem seven_raw_schur_absorb_unif {L A M U D C : ℝ} (hL : 1 ≤ L)
    (hA : A ≤ L ^ (-(4 : ℝ))) (hM : M ≤ L ^ (-(10 : ℝ))) (hU : U ≤ L ^ (2 : ℝ))
    (hD : D ≤ 4 ^ 7 * C * L ^ (-(343 / 100 : ℝ))) :
    A + 2 * (Real.sqrt M * Real.sqrt U) + 2 * D ≤ (3 + 2 * 4 ^ 7 * C) * L ^ (-(343 / 100 : ℝ)) := by
  have hp := zero_lt_one.trans_le hL
  have hr : Real.sqrt M * Real.sqrt U ≤ L ^ (-(4 : ℝ)) := by
    calc _ ≤ Real.sqrt (L ^ (-(10 : ℝ))) * Real.sqrt (L ^ (2 : ℝ)) :=
          mul_le_mul (Real.sqrt_le_sqrt hM) (Real.sqrt_le_sqrt hU) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
         _ = _ := by
           rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
           norm_num
  have hz := Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (-(4 : ℝ)) ≤ -(343 / 100 : ℝ))
  linarith only [hA, hr, hD, hz]

set_option maxHeartbeats 2400000 in
def SevenRawBoundUnif : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (P : KcThm26.CM.MomentParams),
    SevenModelDataUnif L P → weightedBound P.weight (restrictKernel (sharpSource P)
      (P.offMatrix (rawKernel P.ψ P.Y) (P.k * (2 * P.R)))) (C * L ^ (-(343 / 100) : ℝ))

theorem seven_raw_bound_unif : SevenRawBoundUnif := by
  obtain ⟨C, hC, hpure⟩ := GoldbachAppendixC.Pure.seven_pure_contraction
  refine ⟨3 + 2 * 4 ^ 7 * C, by positivity, ?_⟩
  filter_upwards [hpure, seven_raw_rows_budget_unif, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with L hg hrows hL hlog
  intro P D
  let m := P.k * (2 * P.R)
  obtain ⟨_, _, _, he, hψ⟩ := KcThm26.isCutoff_cutoff0
  have hη' : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1 := D.window
  have hψ' : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1 := D.cutoff ▸ hψ
  have he' : ∀ t, P.ψ (-t) = P.ψ t := D.cutoff ▸ he
  have hbound := hg P m D.hFour D.yCap D.scales.dOne (lt_of_lt_of_le zero_lt_one D.scales.sRange.1)
    D.marks D.markRange D.separation D.yLower D.firstLower D.memory D.jHigh D.jLow hη' hψ' he' D.primeMass
  have h40 : 40 ≤ P.firstScale := by linarith only [D.firstLower, hlog]
  have hnon : P.Jp.Nonempty := D.markRange ▸ ⟨0, by decide⟩
  have hb := GoldbachAppendixC.Pure.raw_off_bound P m (sharpSource P) (fun _ _ h => h) D.hFour D.scales hnon hη' hψ' he' D.yCap h40
    D.primeMass (fun z hz => (hbound z hz).1)
  obtain ⟨hA, hM, hU⟩ := hrows P D
  apply P.weighted_bound_mono _ hb
  refine seven_raw_schur_absorb_unif hL hA ?_ hU ?_
  · simpa only [mixedRowBound, mixedSaving, neg_div] using hM
  · rw [D.markRange, card_range]; exact le_of_eq (by ring)

set_option maxHeartbeats 2400000 in
theorem seven_off_major_unif : ∀ᶠ L : ℝ in atTop, ∀ (P : KcThm26.CM.MomentParams),
    SevenModelDataUnif L P →
    weightedBound P.weight (restrictKernel (sharpSource P)
      (P.offMatrix (majorKernel P.ψ P.level P.Y) (P.k * (2 * P.R))))
      (L ^ (-(4 : ℝ)) / 3) := by
  filter_upwards [eventually_ge_atTop (16 * 10 ^ 13 * (180 : ℝ) ^ 7), eventually_ge_atTop (6 : ℝ)] with L hC hL
  intro P D
  let m := P.k * (2 * P.R)
  let c := 1 + 3 * (869 / 200 : ℝ) + 2 * 7
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hP : 1 ≤ P.level := by
    change 1 ≤ (LL P.H) ^ P.A
    rw [← D.logEq, D.arc]; exact Real.one_le_rpow hL1 (by norm_num)
  have he : 2 * Real.exp (-P.firstScale) ≤ L ^ (-2 * 4 - 2 * c - 5) := by
    calc _ ≤ L * L ^ (-2800 : ℝ) := by
           apply mul_le_mul (by linarith) _ (Real.exp_pos _).le hLp.le
           rw [Real.rpow_def_of_pos hLp]
           exact Real.exp_le_exp.mpr (by linarith only [D.firstLower])
         _ = L ^ (1 + (-2800) : ℝ) := by rw [Real.rpow_add hLp, Real.rpow_one]
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num [c])
  have hy : L ^ (5 * (2 * 4 + 2 * c + 5)) ≤ (P.Y : ℝ) := by
    calc _ ≤ L ^ (2799 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num [c])
         _ ≤ _ := by
           have h := calc 4 * L ^ (2799 : ℝ) ≤ L * L ^ (2799 : ℝ) := by gcongr; linarith
                          _ = L ^ (2800 : ℝ) := by
                            conv_lhs => lhs; rw [← Real.rpow_one L]
                            rw [← Real.rpow_add hLp]; norm_num
           linarith only [h, D.yLower]
  have hs := P.numeric_major 4 c D.hFour (by rw [← D.logEq]; linarith)
    (by rw [D.arc, D.marks]; norm_num [c]) (by rw [← D.logEq, D.marks]; exact hC) m
    (D.logEq ▸ D.memory) (D.logEq ▸ he) (D.logEq ▸ hy)
  let Q := 16 * 10 ^ 13 * (180 : ℝ) ^ P.k * P.level ^ 3 * ((m : ℝ) + 1) ^ P.k
  have hQ : 0 ≤ Q := by have hh : 0 ≤ P.level := zero_le_one.trans hP; dsimp [Q]; positivity
  have hMs : 0 ≤ P.majorSaving := by unfold KcThm26.CM.MomentParams.majorSaving; positivity
  obtain ⟨_, _, _, heven, hψ⟩ := KcThm26.isCutoff_cutoff0
  have heven' : ∀ t, P.ψ (-t) = P.ψ t := D.cutoff ▸ heven
  have hη' : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1 := D.window
  have hψ' : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1 := D.cutoff ▸ hψ
  have hmaj := P.off_schur (major_symmetry heven' P.level P.Y) m D.hFour (R := Q * P.majorSaving) (C := Q)
    (mul_nonneg hQ hMs) hQ
    (fun x => P.major_rows m x D.hFour D.scales hη' hψ' D.yCap hP D.primeMass Finset.Nonempty _ hMs
      (Or.inr ⟨fun _ h => h, le_rfl⟩)) (fun x => by
      have hall := P.major_rows m x D.hFour D.scales hη' hψ' D.yCap hP D.primeMass
        (fun _ => True) 1 zero_le_one (Or.inl le_rfl)
      rw [mul_one] at hall
      apply le_trans _ hall
      apply sum_le_sum
      intro y _
      split
      · exact le_rfl
      · rename_i hf; exact (hf trivial).elim)
  rw [← D.logEq] at hs
  exact restrict_weightedBound _ _ P.weight_nonneg _ (by positivity) (P.weighted_bound_mono _ hmaj
    (schur_absorb hL (mul_nonneg hQ hMs) hQ hs.1 hs.2))

set_option maxHeartbeats 3500000 in
def SevenKernelBoundUnif : Prop := ∀ᶠ L : ℝ in Filter.atTop, ∀ (P : KcThm26.CM.MomentParams),
  SevenModelDataUnif L P → ChowlaRMC.weightedBound P.weight
    (restrictKernel (sharpSource P) (P.matrix (P.k * (2 * P.R)))) (L ^ (-(669 / 200 : ℝ)))

set_option maxHeartbeats 2400000 in
theorem seven_kernel_of_raw_unif (hraw : SevenRawBoundUnif) : SevenKernelBoundUnif := by
  obtain ⟨C, hC, hr⟩ := hraw
  obtain ⟨hψ, _, hψ₀, _, _⟩ := KcThm26.isCutoff_cutoff0
  obtain ⟨U, hU, hu⟩ := sharp_unlinked_seven_unif KcThm26.cutoff0 hψ hψ₀
  filter_upwards [hr, seven_off_major_unif, eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop (by norm_num : 0 < (17 / 200 : ℝ))).eventually_ge_atTop (U + C + 1)] with L hraw hmajor hL hlarge
  intro P D
  let m := P.k * (2 * P.R)
  have hp : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have hdiag := hu P D.window D.cutoff D.marks D.arc D.hFour D.scales D.primeMass
    (D.logEq ▸ hL) (D.logEq ▸ D.yLower) (D.logEq ▸ D.logY) m
  rw [← D.logEq] at hdiag
  have hs := bound_sum (bound_sum hdiag (hraw P D)) (bound_neg (hmajor P D))
  have hmat : restrictKernel (sharpSource P) (P.matrix m) = fun x y =>
      restrictKernel (sharpSource P) (P.diagMatrix m) x y +
      restrictKernel (sharpSource P) (P.offMatrix (rawKernel P.ψ P.Y) m) x y +
        -restrictKernel (sharpSource P) (P.offMatrix (majorKernel P.ψ P.level P.Y) m) x y := by
    funext x y
    by_cases h : sharpSource P x ∧ sharpSource P y
    · simp only [restrictKernel, ite_eq_left h]
      by_cases hxy : x.2 = y.2
      · simp [KcThm26.CM.MomentParams.diagMatrix, KcThm26.CM.MomentParams.offMatrix, hxy]
      · simpa only [KcThm26.CM.MomentParams.diagMatrix, KcThm26.CM.MomentParams.offMatrix,
          ite_eq_right hxy, zero_add, sub_eq_add_neg] using P.matrix_as_split m x y
    · simp [restrictKernel, h]
  change weightedBound _ (restrictKernel _ (P.matrix m)) _
  rw [hmat]
  apply P.weighted_bound_mono _ hs
  have h1' := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (-(769 / 200) : ℝ) ≤ -(343 / 100 : ℝ))
  have h2' := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (-(4 : ℝ)) ≤ -(343 / 100 : ℝ))
  calc U * L ^ (-(769 / 200) : ℝ) + C * L ^ (-(343 / 100) : ℝ) + L ^ (-(4 : ℝ)) / 3 ≤
      (U + C + 1) * L ^ (-(343 / 100) : ℝ) := by
        have hz := Real.rpow_nonneg hp.le (-(4 : ℝ))
        linarith only [mul_le_mul_of_nonneg_left h1' hU.le, h2', hz]
       _ ≤ L ^ (17 / 200 : ℝ) * L ^ (-(343 / 100) : ℝ) := mul_le_mul_of_nonneg_right hlarge (by positivity)
       _ = _ := by rw [← Real.rpow_add hp]; norm_num

def SharpMomentAtUnif (θ₂ _ζ ι ϱ E₀ A₀ B₀ : ℝ) (k : ℕ) (ψ : ℝ → ℝ) : Prop := by
  classical
  exact
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ (η : ℝ → ℝ), (∀ u, 0 ≤ η u ∧ η u ≤ 1) →
      ∀ lam : ℕ → ℝ, Family N k lam B₀ θ₂ →
        let L := Real.log (N : ℝ)
        let J := ⌊L ^ ι⌋₊
        let R := 2 ^ ⌊(ϱ * Real.log L / Real.log 2)⌋₊
        let P := markSet N k lam
        let V_i := fun i : Fin k => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
        let V := Vmass N k lam
        let isProdCard := fun (m c : ℕ) =>
          ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧
            c = ∏ i, ∏ p ∈ S i, p
        ∀ M₁ M₂ Y D : ℕ,
          (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
          M₁ * M₂ < N →
          1 ≤ Y → (N : ℝ) ≤ (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) →
          (AY N k lam Y).Nonempty →
          1 ≤ D → Real.exp ((J : ℝ) * lam 1) / 2 ≤ (D : ℝ) →
          D ≤ (4 * Y) ^ (2 * J) →
        ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r_tilde ∈ Set.Icc (0 : ℝ) 1,
          let A_Y := AY N k lam Y
          let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ majorArcs L A₀ Y
          let H_min_rel := fun (u : ℤ) (a b : ℕ) =>
            ((ψ ((u : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
              MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
                (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                  (((u - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
          let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
          let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
          let isProdOn := fun (U : Finset (Fin k)) (n : ℕ) =>
            ∃ f : Fin k → ℕ, (∀ i ∈ U, f i ∈ P i) ∧ n = ∏ i ∈ U, f i
          let goodState := fun (c : ℕ) (r : ℝ) =>
            (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
              ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
                (Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
            (∀ I : Finset (Fin k), ∀ hI : I.Nonempty,
              let i_star := I.max' hI
              let lam_star := lam ((i_star : ℕ) + 1)
              let Z_set := (Finset.Icc 1 N).filter (isProdOn (I.erase i_star))
              let T_set := (Finset.Icc 1 N).filter (isProdOn (Finset.univ \ I))
              let V_out := ∏ i ∈ Finset.univ \ I, V_i i
              let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
                (fun b => c / b)
              let badT := fun (Tf : ℕ) =>
                ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
                  d₁ * Z₁ ≠ d₂ * Z₂ ∧
                  distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
                    100 * Real.exp (-lam_star)
              ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
          let W_bound : ℤ := 520 * (D : ℤ) * (Y : ℤ) + 20
          let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
          let r_rel := fun (w : ℤ × ℤ) =>
            ((-(Int.gcdB w.1 w.2 : ℝ) + r_tilde * (Int.gcdA w.1 w.2 : ℝ)) /
              ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)))
          let W_box :=
            ((Finset.Icc (-W_bound) W_bound) ×ˢ (Finset.Icc (-W_bound) W_bound)).filter
              (fun w =>
                Int.gcd w.1 w.2 = 1 ∧
                1 ≤ s * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) ∧
                s * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) ≤ 16 ∧
                1 ≤ t₀ * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) -
                  ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ∧
                t₀ * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) -
                  ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ≤ 2)
          let relStates := (W_box ×ˢ C_set).filter (fun sc => goodState sc.2 (r_rel sc.1))
          let validLoop := fun (γ : Fin (2 * R + 1) → (ℤ × ℤ) × ℕ) =>
            (γ ⟨0, Nat.succ_pos _⟩).1 = (1, 0) ∧
            (γ ⟨2 * R, Nat.lt_succ_self _⟩).1 = (1, 0) ∧
            (∀ j : Fin (2 * R),
              let u := γ j.castSucc
              let u' := γ j.succ
              let d := Nat.gcd u.2 u'.2
              (u.2 / d) ∈ A_Y ∧ (u'.2 / d) ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧
              (d : ℤ) ∣ (u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) ∧
            (∀ p ∈ Finset.univ.biUnion (fun j : Fin (2 * R + 1) => (γ j).2.primeFactors),
              ∀ j₁ j₂ : Fin (2 * R + 1), p ∣ (γ j₁).2 → p ∣ (γ j₂).2 →
                (p : ℤ) ∣ ((γ j₁).1.1 * (γ j₂).1.2 - (γ j₁).1.2 * (γ j₂).1.1))
          let M_R : ℂ :=
            ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (2 * R + 1) => relStates)).filter validLoop,
              (κ_J : ℂ) *
                (∏ p ∈ Finset.univ.biUnion (fun j : Fin (2 * R + 1) => (γ j).2.primeFactors),
                  (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) *
                (∏ j : Fin (2 * R),
                  let u := γ j.castSucc
                  let u' := γ j.succ
                  let d := Nat.gcd u.2 u'.2
                  let b := u.2 / d
                  let a := u'.2 / d
                  let detw : ℤ := u.1.1 * u'.1.2 - u.1.2 * u'.1.1
                  (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
                    η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
                    H_min_rel ((-detw) / (d : ℤ)) a b)
          ‖M_R‖ ≤ C' * L ^ (-(2 * (R : ℝ)) * E₀)

set_option maxHeartbeats 3500000 in
private theorem weak_from_sharp_unif (P : KcThm26.CM.MomentParams) (hY : 1 ≤ P.Y) (c : ℕ) (ρ : ℝ)
    (h : ∀ b ∈ P.divisors c, ∀ l ∈ Icc 1 ⌊(P.Y : ℝ) ^ (49 / 100 : ℝ)⌋₊,
      (P.Y : ℝ) ^ (-(51 / 100) : ℝ) < ChowlaRUON.distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * ρ)) :
    ∀ b ∈ P.divisors c, ∀ l ∈ Icc 1 ⌊(P.Y : ℝ) ^ (1 / 5 : ℝ)⌋₊,
      (P.Y : ℝ) ^ (-(7 : ℝ) / 10) < ChowlaRUON.distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * ρ) := by
  intro b hb l hl
  have hy : 1 ≤ (P.Y : ℝ) := by exact_mod_cast hY
  apply lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (-(7 : ℝ) / 10) ≤ -(51 / 100 : ℝ)))
  exact h b hb l (mem_Icc.mpr ⟨(mem_Icc.mp hl).1, (mem_Icc.mp hl).2.trans
    (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hy (by norm_num)))⟩)

set_option maxHeartbeats 3500000 in
theorem sevenMoment_of_kernel_unif (hb : SevenKernelBoundUnif) :
    SharpMomentAtUnif (1 / 1000) (99 / 100) (49 / 50) (99 / 100) (163 / 50) (869 / 200) (91105 / 4) 7 KcThm26.cutoff0 := by
  let k : ℕ := 7
  let θ₂ : ℝ := 1 / 1000
  let ϱ : ℝ := 99 / 100
  let ι : ℝ := 49 / 50
  let B₀ : ℝ := 91105 / 4
  have hϱ0 : 0 < ϱ := by norm_num [ϱ]
  have hk1 : 1 ≤ k := by decide
  intro δ _hδ _hδ'
  have hLt : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hevx : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 20 ≤ x ∧ 2 * (k : ℝ) ≤ x ^ (1 - ϱ) ∧ 8 ≤ x ^ (1 - θ₂) :=
    (Filter.eventually_ge_atTop _).and (((tendsto_rpow_atTop (by norm_num [ϱ] : 0 < 1 - ϱ)).eventually_ge_atTop _).and
      ((tendsto_rpow_atTop (by norm_num [θ₂] : 0 < 1 - θ₂)).eventually_ge_atTop _))
  obtain ⟨Ne, hNe⟩ := Filter.eventually_atTop.mp (hLt.eventually (hevx.and hb))
  refine ⟨1, one_pos, max Ne 4, le_max_right .., ?_⟩
  intro N hN η hη01 lam hF
  have hN4 : 4 ≤ N := (le_max_right ..).trans hN
  have hN3 : 3 ≤ N := by omega
  obtain ⟨⟨hL20, hLϱ, hLθ⟩, hkernel⟩ := hNe N ((le_max_left ..).trans hN)
  have hB0 : 0 < B₀ := by norm_num [B₀]
  have hB2 : (2 : ℝ) ≤ B₀ := by norm_num [B₀]
  obtain ⟨h40, hlamk, hHsub⟩ := MinRed.family_large hF hB2 (by norm_num [θ₂]) hL20
  intro L J R P V_i V isProdCard M₁ M₂ Y D hM₁ hM₂ hMN hY1 hNY hAYne hD1 hDlo hDhi s hs t₀ ht₀ r hr
    A_Y m_arc H_min_rel κ_J distInt isProdOn goodState W_bound C_set r_rel W_box relStates
    validLoop M_R
  have hLbig : (1296 : ℝ) ≤ L := le_trans MinRed.exp_twenty_ge hL20
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlam1 := MinRed.lam_one_pos hF hB0 hN3
  have hle1 := MinRed.lam_one_le hF hB0 hN3
  have h7 := MinRed.lam_seven_le hF hB0 hN3
  have hmono := MinRed.lam_mono hF hB0 hN3
  have hlamk' : lam k ≤ L ^ θ₂ := hF.2.1
  have hNexp : Real.exp L = (N : ℝ) := Real.exp_log (by positivity)
  have hg : KcThm26.CM.GoodScale N k lam := by
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have hcond : ∀ i < j, 2 * lam (i + 1) ≤ lam (j + 1) := by
        intro i hi
        have h7' := h7 (i + 1) (j + 1) (by omega) (by omega) (by omega)
        have hpos := lt_of_lt_of_le hlam1 (hle1 (i + 1) (by omega) (by omega))
        linarith
      unfold KcThm26.CM.sc
      exact ite_eq_left hcond
    · rw [← hNexp]
      apply Real.exp_le_exp.mpr
      have := hmono (j + 1) k (by omega) (by omega) le_rfl
      linarith
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j) :=
    fun i j hij => MinRed.markSet_disjoint hF hB0 hN3 hij
  have hv : ∀ j ∈ Finset.range k, (1 : ℝ) / 30 ≤ Vj lam N j := by
    intro j hj
    have hjk := Finset.mem_range.mp hj
    have h := ((MinRed.Vi_bounds hF hB0 hN4 h40 hlamk hHsub).1 ⟨j, hjk⟩).1
    have h2 := KcThm26.CM.Vj_eq hg ⟨j, hjk⟩
    simp only at h2
    rw [h2]
    exact h
  have hR : (R : ℝ) ≤ L ^ ϱ := KcThm26.CM.R_le hL1 hϱ0.le
  have hsplitϱ : L ^ (1 - ϱ) * L ^ ϱ = L := by
    rw [← Real.rpow_add hLpos]; simp
  have hm : ((k * (2 * R) : ℕ) : ℝ) ≤ L := by
    push_cast
    calc (k : ℝ) * (2 * R) = 2 * k * R := by ring
      _ ≤ 2 * k * L ^ ϱ := by gcongr
      _ ≤ L ^ (1 - ϱ) * L ^ ϱ := by gcongr
      _ = L := hsplitϱ
  have hJ1 : L ^ ι ≤ (J : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  let PP : KcThm26.CM.MomentParams := ⟨lam, J, R, 869 / 200, k, η, KcThm26.cutoff0, N, range k, M₁, M₂, Y, D, s, t₀, r⟩
  have hfs : lam 1 ≤ PP.firstScale := by
    have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    unfold KcThm26.CM.MomentParams.firstScale
    rw [dite_eq_left hne]
    apply Finset.le_inf'
    intro j hj
    have hjk := Finset.mem_range.mp hj
    show lam 1 ≤ KcThm26.CM.sc lam j
    rw [hg.1 j hjk]
    exact hle1 (j + 1) (by omega) (by omega)
  have hfsB : B₀ * Real.log L ≤ PP.firstScale := hF.1.trans hfs
  obtain ⟨a, ha⟩ := hAYne
  have haY := Finset.mem_filter.mp ha
  have haIcc := Finset.mem_Icc.mp haY.1
  obtain ⟨f, hf, hfa⟩ := (MinRed.inA_iff_prod hdisj a).mp haY.2
  have hfm : ∀ i : Fin k, (1 ≤ f i ∧ f i ≤ N) ∧ Nat.Prime (f i) ∧ ¬ (f i ∣ N) ∧
      Real.exp (lam ((i : ℕ) + 1)) < (f i : ℝ) ∧ (f i : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) :=
    fun i => MinRed.mem_markSet.mp (hf i)
  have hapos : 0 < a := by
    rw [hfa]
    exact Finset.prod_pos (fun i _ => (hfm i).2.1.pos)
  have hYlow : L ^ (B₀ - 2) ≤ (Y : ℝ) := by
    let i0 : Fin k := ⟨0, by omega⟩
    have hdvd : f i0 ∣ a := by rw [hfa]; exact Finset.dvd_prod_of_mem f (Finset.mem_univ _)
    have hle : (f i0 : ℝ) ≤ a := by exact_mod_cast Nat.le_of_dvd hapos hdvd
    have hlt : Real.exp (lam 1) < (f i0 : ℝ) := by simpa using (hfm i0).2.2.2.1
    have hexp : L ^ B₀ ≤ Real.exp (lam 1) := by
      rw [Real.rpow_def_of_pos hLpos]
      apply Real.exp_le_exp.mpr
      have := hF.1
      change B₀ * Real.log L ≤ lam 1 at this
      linarith
    have ha4 : (a : ℝ) ≤ 4 * Y := by exact_mod_cast haIcc.2
    have hsq : L ^ B₀ = L ^ (B₀ - 2) * L ^ (2 : ℝ) := by
      rw [← Real.rpow_add hLpos]; ring_nf
    have hL2 : (4 : ℝ) ≤ L ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith
    have hpos : 0 ≤ L ^ (B₀ - 2) := Real.rpow_nonneg hLpos.le _
    have h4 := mul_le_mul_of_nonneg_left hL2 hpos
    linarith
  have hYup : (Y : ℝ) ≤ Real.exp (4 * L ^ θ₂) := by
    have hYa : (Y : ℝ) ≤ a := by exact_mod_cast haIcc.1
    have hprod : (a : ℝ) ≤ ∏ i : Fin k, Real.exp (2 * lam ((i : ℕ) + 1)) := by
      rw [hfa]
      push_cast
      exact Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => (hfm i).2.2.2.2)
    rw [← Real.exp_sum, Fin.sum_univ_eq_sum_range (fun i => 2 * lam (i + 1)), ← Finset.mul_sum]
      at hprod
    have hsum := KcThm26.CM.lam_sum_le hlam1.le hF.2.2 k hk1 le_rfl
    calc (Y : ℝ) ≤ a := hYa
      _ ≤ _ := hprod
      _ ≤ Real.exp (4 * L ^ θ₂) := Real.exp_le_exp.mpr (by linarith)
  have hθsplit : L ^ (1 - θ₂) * L ^ θ₂ = L := by
    rw [← Real.rpow_add hLpos]; simp
  have hθ8 : 8 * L ^ θ₂ ≤ L := by
    calc 8 * L ^ θ₂ ≤ L ^ (1 - θ₂) * L ^ θ₂ := by gcongr
      _ = L := hθsplit
  have hYH : 4 * Y ≤ N := by
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h := Real.exp_one_gt_d9
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have : (4 : ℝ) * Y ≤ N := by
      calc (4 : ℝ) * Y ≤ Real.exp 2 * Real.exp (4 * L ^ θ₂) := by gcongr
        _ = Real.exp (2 + 4 * L ^ θ₂) := (Real.exp_add _ _).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
        _ = N := hNexp
    exact_mod_cast this
  have hsc : ScaleConditions lam N k (Finset.range k) M₁ M₂ Y D s t₀ r :=
    ⟨Finset.card_range k, hY1, hD1, hs, ht₀, hr⟩
  have hYlarge : L ^ (2800 : ℝ) ≤ 4 * (Y : ℝ) := by
    have hy := (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num [B₀] : (2800 : ℝ) ≤ B₀ - 2)).trans hYlow
    linarith
  have hfirst : 2800 * Real.log L ≤ PP.firstScale := (mul_le_mul_of_nonneg_right
    (by norm_num [B₀] : (2800 : ℝ) ≤ B₀) (Real.log_nonneg hL1)).trans hfsB
  have hsep (j : ℕ) (hj : j < 6) : 7 * PP.logScale j ≤ PP.logScale (j + 1) := by
    change 7 * KcThm26.CM.sc lam j ≤ KcThm26.CM.sc lam (j + 1)
    rw [hg.1 j (by dsimp [k]; omega), hg.1 (j + 1) (by dsimp [k]; omega)]
    exact hF.2.2 _ (by omega) (by omega)
  have hpower : L ^ ϱ / 2 ≤ (R : ℝ) := by
    have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hfr := Nat.lt_floor_add_one (ϱ * Real.log L / Real.log 2)
    have hreal : L ^ ϱ = (2 : ℝ) ^ (ϱ * Real.log L / Real.log 2) := by
      rw [Real.rpow_def_of_pos hLpos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; field_simp
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    rw [hreal]
    calc _ ≤ (2 : ℝ) ^ ((⌊ϱ * Real.log L / Real.log 2⌋₊ : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hfr.le
         _ = (R : ℝ) * 2 := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_natCast]; norm_cast
  have hlogY : Real.log (Y : ℝ) ≤ 4 * L ^ θ₂ := by
    have hh := Real.log_le_log (by exact_mod_cast hY1 : 0 < (Y : ℝ)) hYup
    rwa [Real.log_exp] at hh
  have hdata : SevenModelDataUnif L PP := ⟨rfl, rfl, rfl, hη01, rfl, rfl, hN4, hsc, hv, hYH,
    hYlarge, hlogY, hfirst, hsep, hJ1, Nat.floor_le (Real.rpow_nonneg hLpos.le _), hm, hR, hpower⟩
  have hbound := hkernel PP hdata
  have hAY : A_Y = PP.active := KcThm26.CM.AY_eq hg hdisj Y
  have hVV : V = VV lam N (Finset.range k) := (KcThm26.CM.VV_eq hg).symm
  have hκ : κ_J = PP.κ := by
    simp only [κ_J, KcThm26.CM.MomentParams.κ]
    rw [hVV]
  have hZ : ∀ U : Finset (Fin k), (Finset.Icc 1 N).filter (isProdOn U) =
      PP.productsOn (U.map Fin.valEmbedding) := by
    intro U
    ext n
    simp only [Finset.mem_filter, KcThm26.CM.MomentParams.productsOn]
    exact and_congr_right (fun _ => KcThm26.CM.prodOn_iff hg U n)
  have hgood : ∀ cc ρ, goodState cc ρ ↔ PP.good cc ρ ∧
      (∀ b ∈ PP.divisors cc, ∀ l ∈ Icc 1 ⌊(PP.Y : ℝ) ^ (49 / 100 : ℝ)⌋₊,
       (PP.Y : ℝ) ^ (-(51 / 100) : ℝ) < ChowlaRUON.distInt ((l : ℝ) * ((cc / b : ℕ) : ℝ) * ρ)) := by
    intro cc ρ
    simp only [goodState, KcThm26.CM.MomentParams.good]
    rw [hAY]
    simp only [neg_div]
    refine (and_congr Iff.rfl ?_).trans (show (_ ∧ _) ↔ (_ ∧ _) ∧ _ from
      ⟨fun h => ⟨⟨by simpa only [neg_div] using weak_from_sharp_unif PP hY1 cc ρ h.1, h.2⟩, h.1⟩,
        fun h => ⟨h.2, h.1.2⟩⟩)
    refine Iff.trans ?_ (KcThm26.CM.forall_fin_subsets _)
    refine forall_congr' (fun I => forall_congr' (fun hI => ?_))
    have hmax := KcThm26.CM.max'_map_val I hI hI.map
    have hlamI : lam ((I.max' hI : ℕ) + 1) = PP.logScale ((I.max' hI : Fin k) : ℕ) :=
      (hg.1 _ (I.max' hI).2).symm
    have hsd : PP.Jp \ I.map Fin.valEmbedding = (Finset.univ \ I).map Fin.valEmbedding :=
      (KcThm26.CM.sdiff_map I).symm
    have hVo : VV PP.lam PP.H ((Finset.univ \ I).map Fin.valEmbedding) =
        ∏ i ∈ Finset.univ \ I, V_i i := KcThm26.CM.VV_map hg _
    have her : (I.map Fin.valEmbedding).erase ((I.max' hI : Fin k) : ℕ) =
        (I.erase (I.max' hI)).map Fin.valEmbedding := (KcThm26.CM.erase_map I _).symm
    rw [hmax, hsd, hVo, ← hlamI]
    apply iff_of_eq
    congr 2
    rw [hZ, hZ]
    ext T
    simp only [Finset.mem_filter]
    refine and_congr_right (fun _ => ?_)
    rw [KcThm26.CM.MomentParams.exceptional, her, ← hlamI]
    exact Iff.rfl
  have hcset : ∀ cc, cc ∈ C_set ↔ cc ∈ PP.cset := by
    intro cc
    simp only [C_set, KcThm26.CM.MomentParams.cset, Finset.mem_filter]
    exact and_congr_right (fun _ => KcThm26.CM.prodCard_iff hg (J + 1) cc)
  have hstates : relStates = sharpStates PP := by
    ext u
    simp only [relStates, sharpStates, KcThm26.CM.MomentParams.states, Finset.mem_filter,
      Finset.mem_product]
    rw [hcset u.2, hgood]
    exact and_assoc.symm
  have hmoment : M_R = sharpMoment PP (2 * R) := by
    unfold M_R sharpMoment
    apply Finset.sum_congr
    · ext γ
      rw [Finset.mem_filter, Finset.mem_filter, hstates]
      refine and_congr_right (fun _ => ?_)
      simp only [validLoop, KcThm26.CM.MomentParams.allowed, hAY]
      have hzero : (⟨0, Nat.succ_pos _⟩ : Fin (2 * R + 1)) = 0 := Fin.ext (by simp)
      rw [hzero]
      exact Iff.rfl
    intro γ _
    rw [hκ]
    apply congrArg (fun a : ℂ => (PP.κ : ℂ) *
      (∏ p ∈ ChowlaRMC.pathPrimes γ, ((1 : ℝ) : ℂ) / ((p : ℂ) + 1)) * a)
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [KcThm26.CM.MomentParams.edge, hVV]
    rfl
  have hRn : 0 < R := by dsimp [R]; positivity
  have hV : 0 < VV PP.lam PP.H PP.Jp := prod_pos fun j hj => lt_of_lt_of_le (by norm_num) (hv _ hj)
  have hκenergy := PP.boundary_energy hN4 (by change (range 7).card = 7; simp) hV
  rw [one_mul, hmoment, sharp_moment_pairing PP hN4 (by change (range 7).card = 7; simp) (2 * R) (by omega)]
  have hg := ChowlaRMC.pairing_iterate_bound PP.weight_nonneg
    (Real.rpow_nonneg hLpos.le (-(669 / 200) : ℝ)) hbound PP.boundary (2 * R)
  apply (hg.trans (mul_le_mul_of_nonneg_left hκenergy (by positivity))).trans
  rw [mul_one, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
  apply Real.rpow_le_rpow_of_exponent_le hL1
  push_cast; nlinarith only [Nat.cast_nonneg (α := ℝ) R]

theorem sevenMoment_unif :
    SharpMomentAtUnif (1 / 1000) (99 / 100) (49 / 50) (99 / 100) (163 / 50) (869 / 200) (91105 / 4) 7 KcThm26.cutoff0 :=
  sevenMoment_of_kernel_unif (seven_kernel_of_raw_unif seven_raw_bound_unif)

end
end GoldbachCor110
