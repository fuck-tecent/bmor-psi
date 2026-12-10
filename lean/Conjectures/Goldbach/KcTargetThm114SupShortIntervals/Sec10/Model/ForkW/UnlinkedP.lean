import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Contr.Base
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Model.ForkW.Pos

/-! Section 10, block (a1): the unlinked operator bound (`unlinked_main` of
KcTargetThm26BilinearV2/Minor/Contr/Base) for a general position predicate `pos`. -/

namespace KcThm26.CM.GW

noncomputable section

open ChowlaRUON ChowlaRMC Classical KcThm26.CM

/-- The unlinked operator bound (forked from `ChowlaRUON.mainProp_holds`): only the
mark-dependent inputs `Ad_facts` and the lower bound `2 L^{A₀} ≤ Y` change. -/
theorem unlinked_mainP {A₀ : ℝ} (hA₀ : 0 < A₀) (k : ℕ)
    (η : ℝ → ℝ) (hη01 : ∀ u, 0 ≤ η u ∧ η u ≤ 1)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℕ → ℝ) (H : ℕ), 4 ≤ H → ∀ Jp : Finset ℕ, Jp.card = k →
      (∀ j ∈ Jp, (1 : ℝ) / 30 ≤ Vj lam H j) →
      ∀ (pos : Point → Prop) (M N₀ Y D : ℕ), 1 ≤ Y → 1 ≤ LL H ^ A₀ → 2 * LL H ^ A₀ ≤ (Y : ℝ) → 1 ≤ D →
      ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ : ℝ, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ∀ d : ℕ, D ≤ d → ∀ v : ℤ × ℤ, Int.gcd v.1 v.2 = 1 →
        ∀ g₁ g₂ : (ℤ × ℤ) × ℕ → ℂ,
          ‖∑ u ∈ WgoodP pos Y D d s r v ×ˢ Ad lam H Jp Y d,
              ∑ u' ∈ (WgoodP pos Y D d s r v ×ˢ Ad lam H Jp Y d).filter
                (fun u' => Nat.Coprime u.2 u'.2),
              star (g₁ u) * g₂ u' *
                ((η ((u'.2 : ℝ) / (Y : ℝ)) * η ((u.2 : ℝ) / (Y : ℝ)) *
                  Real.sqrt (mwt lam H Jp u'.2 * mwt lam H Jp u.2)) : ℂ) *
                Hrel ψ (LL H ^ A₀) Y ((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ)) u'.2 u.2‖ ≤
            C * (LL H ^ (-A₀) + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1) *
              Real.sqrt (∑ u ∈ WgoodP pos Y D d s r v ×ˢ Ad lam H Jp Y d, ‖g₁ u‖ ^ 2) *
              Real.sqrt (∑ u' ∈ WgoodP pos Y D d s r v ×ˢ Ad lam H Jp Y d,
                ‖g₂ u'‖ ^ 2) := by
  obtain ⟨Kψ, hKψ0, hKψ⟩ := psi_fourier_exists ψ hψ hψ0
  refine ⟨2 ^ k * 30 ^ k * 230 * 10 ^ 12 * Kψ,
    mul_pos (mul_pos (mul_pos (mul_pos (pow_pos two_pos k) (pow_pos (by norm_num) k))
      (by norm_num)) (by norm_num)) hKψ0, ?_⟩
  intro lam H hH4 Jp hcard hv pos M N₀ Y D hY hP1 hPY' hD s hs t₀ r hr d hDd v hv' g₁ g₂
  simp only [Hrel_eq]
  have hYr : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hYpos : (0 : ℝ) < (Y : ℝ) := by linarith
  have hL0 : 0 ≤ LL H := by
    unfold LL
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))
  have hPpos : 0 < LL H ^ A₀ := by linarith
  have hAf : ∀ a ∈ Ad lam H Jp Y d, a ≠ 0 ∧ (a.divisors.card : ℝ) ≤ 2 ^ k ∧
      0 ≤ mwt lam H Jp a ∧ mwt lam H Jp a ≤ 30 ^ k / (Y : ℝ) := fun a ha =>
    Ad_facts hH4 hcard hv hY a ha
  have hy : 0 ≤ (Y : ℝ) ^ (-(1 : ℝ) / 10) := Real.rpow_nonneg hYpos.le _
  have hl : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hYr
  have hinvP : 0 < 1 / LL H ^ A₀ := one_div_pos.mpr hPpos
  have hN0 : 0 ≤ Kψ * (230 * 10 ^ 12 * (Y : ℝ) * (1 / LL H ^ A₀ + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
      (Real.log (Y : ℝ) + 1)) :=
    mul_nonneg hKψ0.le (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
  have hθ : ∀ θ ∈ marc (LL H ^ A₀) (Y : ℝ), OpBound (WgoodP pos Y D d s r v)
      (fun w w' => ((ψ ((((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
        eZ θ ((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)))
      (Kψ * (230 * 10 ^ 12 * (Y : ℝ) * (1 / LL H ^ A₀ + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
        (Real.log (Y : ℝ) + 1))) := fun θ hθ =>
    W_theta_operator_boundP ψ hKψ0 hKψ (pos := pos)
      hY hP1 hPY' hD hDd hs hr hv' θ hθ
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
      ‖∑ u ∈ WgoodP pos Y D d s r v ×ˢ Ad lam H Jp Y d,
          ∑ u' ∈ WgoodP pos Y D d s r v ×ˢ Ad lam H Jp Y d,
          star (g₁ u) * g₂ u' *
            ((η ((u'.2 : ℝ) / (Y : ℝ)) * η ((u.2 : ℝ) / (Y : ℝ)) *
              Real.sqrt (mwt lam H Jp u'.2 * mwt lam H Jp u.2)) : ℂ) *
            (((ψ ((((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
              ∫ θ in marc (LL H ^ A₀) (Y : ℝ),
                eZ θ ((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (d : ℤ) - (u.2 : ℤ) + (u'.2 : ℤ)))‖ ≤
        Kψ * (230 * 10 ^ 12 * (Y : ℝ) * (1 / LL H ^ A₀ + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
          (Real.log (Y : ℝ) + 1)) * (30 ^ k / (Y : ℝ)) *
          Real.sqrt (∑ u ∈ WgoodP pos Y D d s r v ×ˢ Ad lam H Jp Y d, ‖g₁ u‖ ^ 2) *
          Real.sqrt (∑ u ∈ WgoodP pos Y D d s r v ×ˢ Ad lam H Jp Y d, ‖g₂ u‖ ^ 2) :=
    fun g₁ g₂ => theta_parseval_bound (WgoodP pos Y D d s r v) (Ad lam H Jp Y d)
      (fun a => η ((a : ℝ) / (Y : ℝ)) * Real.sqrt (mwt lam H Jp a))
      (fun a' a => ((η ((a' : ℝ) / (Y : ℝ)) * η ((a : ℝ) / (Y : ℝ)) *
        Real.sqrt (mwt lam H Jp a' * mwt lam H Jp a)) : ℂ)) hω
      (fun w w' => ((ψ ((((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ))
      (fun w w' => (-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ))
      (marc (LL H ^ A₀) (Y : ℝ)) (marc_measurable _ _) (marc_subset _ _) _ (30 ^ k / (Y : ℝ))
      hN0 hc hθ g₁ g₂
  have hmob := coprime_filter_bound (WgoodP pos Y D d s r v ×ˢ Ad lam H Jp Y d)
    (fun u => u.2)
    (fun u u' => ((η ((u'.2 : ℝ) / (Y : ℝ)) * η ((u.2 : ℝ) / (Y : ℝ)) *
      Real.sqrt (mwt lam H Jp u'.2 * mwt lam H Jp u.2)) : ℂ))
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

end

end KcThm26.CM.GW
