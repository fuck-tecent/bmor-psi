import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P062

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Unl.
Source SHA256 3cfff9c0c6cb6ee02b4355c79095182becea268a28ed9a77eb251a2d15fa9dde; Git blob d7b353bc19b0cf8630a1e320fbc40bce1d132da1.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! H-C1, MinContrShift: the unlinked operator bound with the weight `h`, forked from
`KcThm26.CM.unlinked_main` (KcTargetThm26BilinearV2/Minor/Contr/Base.lean, itself forked from
`ChowlaRUON.mainProp_holds`), on the position sets `wgS` of arbitrary radius (Lat.lean), with a
real level `P` in place of `LL H ^ A₀`. -/

namespace KcThm26.CM.KSC

noncomputable section

open ChowlaRUON ChowlaRMC KcThm26.CM Classical

set_option maxHeartbeats 1000000 in
theorem unlinked_mainS {k : ℕ} (η : ℝ → ℝ) (hη01 : ∀ u, 0 ≤ η u ∧ η u ≤ 1)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℕ → ℝ) (H : ℕ), 4 ≤ H → ∀ Jp : Finset ℕ, Jp.card = k →
      (∀ j ∈ Jp, (1 : ℝ) / 30 ≤ Vj lam H j) →
      ∀ (W : Finset Point) (s r : ℝ), PosOK W s r → s ∈ Set.Icc (1 : ℝ) 16 →
      ∀ (Y D d : ℕ) (P : ℝ), 1 ≤ Y → 1 ≤ P → 2 * P ≤ (Y : ℝ) → 1 ≤ D → D ≤ d → d < 2 * D →
      ∀ v : Point, Int.gcd v.1 v.2 = 1 → ∀ hw : ℕ → ℂ, (∀ a, ‖hw a‖ ≤ 1) →
        OpBound (wgS W Y d r v ×ˢ Ad lam H Jp Y d) (ukH lam H Jp Y d η ψ P hw)
          (C * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1)) := by
  obtain ⟨Kψ, hKψ0, hKψ⟩ := psi_fourier_exists ψ hψ hψ0
  refine ⟨2 ^ k * 30 ^ k * 690 * 10 ^ 13 * Kψ, by positivity, ?_⟩
  intro lam H hH4 Jp hcard hv W s r hW hs Y D d P hY hP1 hPY hD hDd hd2 v hv' hw hh
  set S := wgS W Y d r v with hSdef
  have hYr : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hYpos : (0 : ℝ) < (Y : ℝ) := by linarith
  have hPpos : 0 < P := by linarith
  have hAf : ∀ a ∈ Ad lam H Jp Y d, a ≠ 0 ∧ (a.divisors.card : ℝ) ≤ 2 ^ k ∧
      0 ≤ mwt lam H Jp a ∧ mwt lam H Jp a ≤ 30 ^ k / (Y : ℝ) := fun a ha =>
    Ad_facts hH4 hcard hv hY a ha
  have hy : 0 ≤ (Y : ℝ) ^ (-(1 : ℝ) / 10) := Real.rpow_nonneg hYpos.le _
  have hl : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hYr
  have hinvP : 0 < 1 / P := one_div_pos.mpr hPpos
  set N0 : ℝ := 3 * (Kψ * (230 * 10 ^ 13 * (Y : ℝ) * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
      (Real.log (Y : ℝ) + 1))) with hN0def
  have hN0 : 0 ≤ N0 :=
    mul_nonneg (by norm_num) (mul_nonneg hKψ0.le
      (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)))
  have hθ : ∀ θ ∈ marc P (Y : ℝ), OpBound S
      (fun w w' => ((ψ ((((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
        eZ θ ((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ))) N0 := fun θ hθ =>
    wg_theta_bound ψ hKψ0 hKψ hψ0 hW hY hP1 hPY hD hDd hd2 hs hv' θ hθ
  have hω : ∀ a ∈ Ad lam H Jp Y d, ∀ a' ∈ Ad lam H Jp Y d,
      ((η ((a' : ℝ) / (Y : ℝ)) * η ((a : ℝ) / (Y : ℝ)) *
        Real.sqrt (mwt lam H Jp a' * mwt lam H Jp a)) : ℂ) =
        (((η ((a' : ℝ) / (Y : ℝ)) * Real.sqrt (mwt lam H Jp a')) *
          (η ((a : ℝ) / (Y : ℝ)) * Real.sqrt (mwt lam H Jp a)) : ℝ) : ℂ) := by
    intro a _ha a' ha'
    rw [Real.sqrt_mul (hAf a' ha').2.2.1]
    push_cast
    ring
  have hc : ∀ a ∈ Ad lam H Jp Y d,
      (η ((a : ℝ) / (Y : ℝ)) * Real.sqrt (mwt lam H Jp a)) ^ 2 ≤ 30 ^ k / (Y : ℝ) := by
    intro a ha
    have h1 := hAf a ha
    have hη := hη01 ((a : ℝ) / (Y : ℝ))
    rw [mul_pow, Real.sq_sqrt h1.2.2.1]
    have hη2 : η ((a : ℝ) / (Y : ℝ)) ^ 2 ≤ 1 := by nlinarith [hη.1, hη.2]
    nlinarith [mul_le_mul_of_nonneg_right hη2 h1.2.2.1, h1.2.2.2]
  have hfull : ∀ g₁ g₂ : (ℤ × ℤ) × ℕ → ℂ,
      ‖∑ u ∈ S ×ˢ Ad lam H Jp Y d, ∑ u' ∈ S ×ˢ Ad lam H Jp Y d,
          star (g₁ u) * g₂ u' *
            ((η ((u'.2 : ℝ) / (Y : ℝ)) * η ((u.2 : ℝ) / (Y : ℝ)) *
              Real.sqrt (mwt lam H Jp u'.2 * mwt lam H Jp u.2)) : ℂ) *
            (((ψ ((((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
              ∫ θ in marc P (Y : ℝ),
                eZ θ ((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ) - (u.2 : ℤ) + (u'.2 : ℤ)))‖ ≤
        N0 * (30 ^ k / (Y : ℝ)) *
          Real.sqrt (∑ u ∈ S ×ˢ Ad lam H Jp Y d, ‖g₁ u‖ ^ 2) *
          Real.sqrt (∑ u ∈ S ×ˢ Ad lam H Jp Y d, ‖g₂ u‖ ^ 2) :=
    fun g₁ g₂ => theta_parseval_bound S (Ad lam H Jp Y d)
      (fun a => η ((a : ℝ) / (Y : ℝ)) * Real.sqrt (mwt lam H Jp a))
      (fun a' a => ((η ((a' : ℝ) / (Y : ℝ)) * η ((a : ℝ) / (Y : ℝ)) *
        Real.sqrt (mwt lam H Jp a' * mwt lam H Jp a)) : ℂ)) hω
      (fun w w' => ((ψ ((((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ))
      (fun w w' => (-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ))
      (marc P (Y : ℝ)) (marc_measurable _ _) (marc_subset _ _) _ (30 ^ k / (Y : ℝ))
      hN0 hc hθ g₁ g₂
  have hmob := fun g₁ g₂ => coprime_filter_bound (S ×ˢ Ad lam H Jp Y d)
    (fun u => u.2)
    (fun u u' => ((η ((u'.2 : ℝ) / (Y : ℝ)) * η ((u.2 : ℝ) / (Y : ℝ)) *
      Real.sqrt (mwt lam H Jp u'.2 * mwt lam H Jp u.2)) : ℂ))
    (fun u u' => ((ψ ((((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
      ∫ θ in marc P (Y : ℝ),
        eZ θ ((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ) - (u.2 : ℤ) + (u'.2 : ℤ)))
    (2 ^ k) _ (mul_nonneg hN0 (by positivity))
    (fun u hu => (hAf u.2 (Finset.mem_product.mp hu).2).1)
    (fun u hu => (hAf u.2 (Finset.mem_product.mp hu).2).2.1)
    hfull g₁ g₂
  intro x y
  have key := hmob (fun u => x u * hw u.2) (fun u => y u * hw u.2)
  have e : ∑ u ∈ S ×ˢ Ad lam H Jp Y d, ∑ u' ∈ S ×ˢ Ad lam H Jp Y d,
      star (x u) * y u' * ukH lam H Jp Y d η ψ P hw u u' =
      ∑ u ∈ S ×ˢ Ad lam H Jp Y d, ∑ u' ∈ (S ×ˢ Ad lam H Jp Y d).filter
          (fun u' => Nat.Coprime u.2 u'.2),
        star (x u * hw u.2) * (y u' * hw u'.2) *
          ((η ((u'.2 : ℝ) / (Y : ℝ)) * η ((u.2 : ℝ) / (Y : ℝ)) *
            Real.sqrt (mwt lam H Jp u'.2 * mwt lam H Jp u.2)) : ℂ) *
          (((ψ ((((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
            ∫ θ in marc P (Y : ℝ),
              eZ θ ((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ) - (u.2 : ℤ) + (u'.2 : ℤ))) := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun u' _ => ?_)
    unfold ukH
    split_ifs with hcop
    · rw [Hrel_eq, star_mul']
      simp only [det]
      ring
    · simp
  have hx : ∑ u ∈ S ×ˢ Ad lam H Jp Y d, ‖x u * hw u.2‖ ^ 2 ≤
      ∑ u ∈ S ×ˢ Ad lam H Jp Y d, ‖x u‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro u _
    rw [norm_mul, mul_pow]
    have h2 : ‖hw u.2‖ ^ 2 ≤ 1 := by
      have := hh u.2
      have h0 := norm_nonneg (hw u.2)
      nlinarith
    calc ‖x u‖ ^ 2 * ‖hw u.2‖ ^ 2 ≤ ‖x u‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = ‖x u‖ ^ 2 := mul_one _
  have hy' : ∑ u ∈ S ×ˢ Ad lam H Jp Y d, ‖y u * hw u.2‖ ^ 2 ≤
      ∑ u ∈ S ×ˢ Ad lam H Jp Y d, ‖y u‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro u _
    rw [norm_mul, mul_pow]
    have h2 : ‖hw u.2‖ ^ 2 ≤ 1 := by
      have := hh u.2
      have h0 := norm_nonneg (hw u.2)
      nlinarith
    calc ‖y u‖ ^ 2 * ‖hw u.2‖ ^ 2 ≤ ‖y u‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = ‖y u‖ ^ 2 := mul_one _
  have hT : 0 ≤ (2 : ℝ) ^ k * (N0 * (30 ^ k / (Y : ℝ))) := by positivity
  have hconst : (2 : ℝ) ^ k * (N0 * (30 ^ k / (Y : ℝ))) =
      2 ^ k * 30 ^ k * 690 * 10 ^ 13 * Kψ * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
        (Real.log (Y : ℝ) + 1) := by
    rw [hN0def]
    field_simp
    ring
  rw [e]
  refine key.trans ?_
  rw [← hconst]
  have hs1 := Real.sqrt_le_sqrt hx
  have hs2 := Real.sqrt_le_sqrt hy'
  calc (2 : ℝ) ^ k * (N0 * (30 ^ k / (Y : ℝ))) *
        Real.sqrt (∑ u ∈ S ×ˢ Ad lam H Jp Y d, ‖x u * hw u.2‖ ^ 2) *
        Real.sqrt (∑ u ∈ S ×ˢ Ad lam H Jp Y d, ‖y u * hw u.2‖ ^ 2)
      ≤ (2 : ℝ) ^ k * (N0 * (30 ^ k / (Y : ℝ))) *
        Real.sqrt (∑ u ∈ S ×ˢ Ad lam H Jp Y d, ‖x u‖ ^ 2) *
        Real.sqrt (∑ u ∈ S ×ˢ Ad lam H Jp Y d, ‖y u‖ ^ 2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hs1 hT) hs2 (Real.sqrt_nonneg _)
        exact mul_nonneg hT (Real.sqrt_nonneg _)

end

end KcThm26.CM.KSC

end SourcePart001

