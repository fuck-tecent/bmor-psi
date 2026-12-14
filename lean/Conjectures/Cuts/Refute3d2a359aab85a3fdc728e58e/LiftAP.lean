import Statements
import Conjectures.Cuts.Refute3d2a359aab85a3fdc728e58e.LiftBase
import Conjectures.Goldbach.GrhProgressionError
open Finset Filter Real ArithmeticFunction
namespace LiftTail

private noncomputable def apTheta (Y Q a : ℕ) : ℝ :=
  ∑ p ∈ (Ioc 0 Y).filter (fun p => Nat.Prime p ∧ p % Q = a % Q), Real.log p

private lemma thetaCompare (Y Q a : ℕ) (hY : 1 ≤ Y) :
    |(∑ k ∈ (range (Y+1)).filter (fun k => k % Q = a % Q), vonMangoldt k) -
      apTheta Y Q a| ≤ 2 * Real.sqrt Y * Real.log Y := by
  let f : ℕ → ℝ := fun k => vonMangoldt k - if k.Prime then Real.log k else 0
  have hf (k : ℕ) : 0 ≤ f k := by
    by_cases hk : k.Prime
    · simp [f, hk, vonMangoldt_apply_prime hk]
    · simp [f, hk]
  have trim : ∑ k ∈ (range (Y+1)).filter (fun k => k % Q = a % Q), vonMangoldt k =
      ∑ k ∈ (Ioc 0 Y).filter (fun k => k % Q = a % Q), vonMangoldt k := by
    symm
    apply sum_subset
    · intro k hk
      simp only [mem_filter, mem_Ioc, mem_range] at *
      exact ⟨by omega, hk.2⟩
    · intro k hk hkn
      simp only [mem_filter, mem_Ioc, mem_range] at *
      have : k = 0 := by omega
      simp [this]
  have heq : (∑ k ∈ (Ioc 0 Y).filter (fun k => k % Q = a % Q), vonMangoldt k) -
      apTheta Y Q a = ∑ k ∈ (Ioc 0 Y).filter (fun k => k % Q = a % Q), f k := by
    simp only [f, apTheta, sum_sub_distrib, ← sum_filter, filter_filter, and_comm]
  rw [trim, heq, abs_of_nonneg (sum_nonneg fun k _ => hf k)]
  calc
    _ ≤ ∑ k ∈ Ioc 0 Y, f k :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ => hf k)
    _ = Chebyshev.psi Y - Chebyshev.theta Y := by
      simp only [Chebyshev.psi, Chebyshev.theta, Nat.floor_natCast, f, sum_sub_distrib,
        ← sum_filter]
    _ ≤ _ := (le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by exact_mod_cast hY))

private lemma growthAP (C : ℝ) (hc : 0 < C) :
    ∀ᶠ Y : ℕ in atTop, ∀ Q : ℕ, 1 ≤ Q → Q^10 ≤ Y →
    C * Real.sqrt Y * Real.log (2 * (Q : ℝ) * Y)^2 + 2 * Real.sqrt Y * Real.log Y ≤
      (Y : ℝ) / Q / 8 := by
  have hl := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0:ℝ) < 4⁻¹ by norm_num)).bound
    (show (0:ℝ) < 1/(8*(9*C+2)) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hl, eventually_ge_atTop 4] with Y h hY Q hQ hqy
  have hy : (4:ℝ) ≤ Y := by exact_mod_cast hY
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hqy' : (Q:ℝ)^10 ≤ Y := by exact_mod_cast hqy
  have hqle : (Q:ℝ) ≤ Y := (le_self_pow₀ hq (by decide : (10:ℕ) ≠ 0)).trans hqy'
  have hq4 : (Q:ℝ) ≤ (Y:ℝ) ^ (4:ℝ)⁻¹ := by
    rw [Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num), Real.rpow_ofNat]
    exact (pow_le_pow_right₀ hq (by decide : (4:ℕ) ≤ 10)).trans hqy'
  have hl1 : 1 ≤ Real.log Y := by
    have ht := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
    have h4 := Real.log_le_log (by norm_num : (0:ℝ)<4) hy
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h4
    norm_num at ht
    linarith
  have ha : 0 ≤ Real.log (2 * (Q:ℝ) * Y) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hq) (by linarith))
  have hb : Real.log (2 * (Q:ℝ) * Y) ≤ 3 * Real.log Y := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ Y by linarith),
      Real.log_le_log (by linarith : (0:ℝ)<Q) hqle]
  have hs : Real.log (Y:ℝ)^2 ≤ 1/(8*(9*C+2)) * ((Y:ℝ) ^ (4:ℝ)⁻¹) := by
    simp only [Real.rpow_ofNat, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (Y:ℝ))),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg Y) _)] at h
    exact h
  have hYp : 0 < (Y:ℝ) := by linarith
  have hQp : 0 < (Q:ℝ) := by linarith
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<8), le_div_iff₀ hQp]
  calc
    _ ≤ (C * Real.sqrt Y * (3 * Real.log Y)^2 + 2 * Real.sqrt Y * (Real.log Y)^2) * 8 * Q := by
      have hl2 : Real.log Y ≤ (Real.log Y)^2 := by nlinarith
      gcongr
    _ = (9*C+2) * Real.sqrt Y * (Real.log Y)^2 * 8 * Q := by ring
    _ ≤ (9*C+2) * Real.sqrt Y * (1/(8*(9*C+2)) * ((Y:ℝ) ^ (4:ℝ)⁻¹)) * 8 *
        ((Y:ℝ) ^ (4:ℝ)⁻¹) := by gcongr
    _ = Real.sqrt Y * ((Y:ℝ) ^ (4:ℝ)⁻¹) * ((Y:ℝ) ^ (4:ℝ)⁻¹) := by field_simp
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hYp, ← Real.rpow_add hYp]
      norm_num


private lemma thetaAP (h : DirichletLZerosOnLine) :
    ∀ᶠ Y : ℕ in atTop, ∀ Q a : ℕ, 1 ≤ Q → Q^10 ≤ Y → Nat.Coprime a Q →
      |apTheta Y Q a - (Y : ℝ) / Q.totient| ≤ (Y:ℝ) / Q.totient / 8 := by
  obtain ⟨C,hC,hg⟩ := Conjectures.Goldbach.GrhProgressionError h
  filter_upwards [growthAP C hC, eventually_ge_atTop 2] with Y hb hy Q a hq hqy ha
  have hφ : 0 < (Q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφq : (Q.totient : ℝ) ≤ Q := by exact_mod_cast Nat.totient_le Q
  have hp := hg Q a Y hq ha hy
  have ht := thetaCompare Y Q a (by omega)
  rw [abs_sub_comm] at ht
  exact (abs_sub_le _ _ _).trans ((add_le_add ht hp).trans
    ((add_comm _ _).le.trans ((hb Q hq hqy).trans (by gcongr))))

private lemma allP_card :
    ∀ᶠ X : ℕ in atTop, ((allP X).card : ℝ) ≤ 20 * X / Real.log X := by
  obtain ⟨z,hz⟩ := eventually_atTop.1 (Chebyshev.eventually_primeCounting_le
    (show (0:ℝ) < 1 by norm_num))
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop z)] with X hx hxz
  have hX : 1 < (X:ℝ) := by exact_mod_cast hx
  have hxx : (X:ℝ) ≤ ((4 * X:ℕ):ℝ) := by push_cast; linarith
  have hl := hz (4 * X:ℕ) (hxz.trans hxx)
  rw [Nat.floor_natCast, ← Nat.primesLE_card_eq_primeCounting] at hl
  have heq : allP X = Nat.primesLE (4*X) := by
    ext p
    simp only [allP, mem_filter, mem_Icc, Nat.mem_primesLE]
    grind [Nat.Prime.one_le]
  rw [heq]
  refine hl.trans ?_
  have hlx := Real.log_pos hX
  have hll := Real.log_le_log (by linarith : (0:ℝ)<X) hxx
  have hnum : (Real.log 4 + 1) * ((4*X:ℕ):ℝ) ≤ 20 * X := by
    push_cast
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  exact div_le_div₀ (by positivity) hnum hlx hll

private lemma thetaDiff (X Q a : ℕ) (hx : 2 ≤ X) :
    apTheta (2*X) Q a - apTheta X Q a ≤ ((lowP X Q a).card : ℝ) * (2 * Real.log X) := by
  let U := (Ioc 0 (2*X)).filter (fun p => p.Prime ∧ p % Q = a % Q)
  let V := (Ioc 0 X).filter (fun p => p.Prime ∧ p % Q = a % Q)
  have hsub : V ⊆ U := by
    intro p hp
    simp only [U,V,mem_filter,mem_Ioc] at *
    exact ⟨⟨hp.1.1, by omega⟩,hp.2⟩
  have hl : U \ V ⊆ lowP X Q a := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    simp only [U,V,mem_filter,mem_Ioc,lowP,mem_Icc] at hp ⊢
    exact ⟨⟨by grind, hp.1.1.2⟩,hp.1.2⟩
  have hX : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hpos : 0 < (X:ℝ) := by linarith
  change (∑ p ∈ U, Real.log p) - (∑ p ∈ V, Real.log p) ≤ _
  rw [← sum_sdiff hsub, add_sub_cancel_right]
  calc
    _ ≤ ∑ _p ∈ U \ V, (2 * Real.log X) := by
      refine sum_le_sum fun p hp => ?_
      have hp' := (mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp hp).1).1)
      have hh : (p:ℝ) ≤ 2 * X := by exact_mod_cast hp'.2
      have hh' := Real.log_le_log (by exact_mod_cast hp'.1 : (0:ℝ)<p) hh
      rw [Real.log_mul (by norm_num) hpos.ne'] at hh'
      linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hX]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hlog := Real.log_nonneg (by linarith : (1:ℝ) ≤ X)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hl) (by positivity)

private lemma thetaHigh (X Q a : ℕ) (hx : 2 ≤ X) :
    ((highP X Q a).card : ℝ) * Real.log X ≤ apTheta (4*X) Q a := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum (s := highP X Q a) (g := fun p : ℕ => Real.log p) ?_).trans ?_
  · intro p hp
    have hp' := (mem_Icc.mp (mem_filter.mp hp).1).1
    exact Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) (by exact_mod_cast hp')
  · unfold apTheta
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [mem_filter,mem_Ioc,highP,mem_Icc] at *
      exact ⟨⟨by omega,hp.1.2⟩,hp.2⟩
    · intro p hp _
      exact Real.log_nonneg (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1)


theorem apBounds (h : DirichletLZerosOnLine) :
    ∃ X₀ : ℕ, ∀ X Q : ℕ, X₀ ≤ X → 1 ≤ Q → Q^10 ≤ X → AP X Q := by
  obtain ⟨X₀,h₀⟩ := eventually_atTop.1 ((thetaAP h).and (allP_card.and (eventually_ge_atTop 2)))
  refine ⟨X₀, ?_⟩
  intro X Q hx hq hqx
  obtain ⟨ht,hall,hx2⟩ := h₀ X hx
  refine ⟨hall, ?_⟩
  intro a ha
  have hl := (abs_le.mp ((h₀ (2*X) (by omega)).1 Q a hq (by omega) ha)).1
  have hu := (abs_le.mp (ht Q a hq hqx ha)).2
  have h4 := (abs_le.mp ((h₀ (4*X) (by omega)).1 Q a hq (by omega) ha)).2
  push_cast at hl h4
  have hφ : 0 < (Q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφq : (Q.totient : ℝ) ≤ Q := by exact_mod_cast Nat.totient_le Q
  have hQ : 0 < (Q:ℝ) := by linarith
  have hlog := Real.log_pos (by exact_mod_cast hx2 : (1:ℝ) < X)
  have hquo : (X:ℝ) / Q ≤ (X:ℝ) / Q.totient := by gcongr
  have hpos : 0 ≤ (X:ℝ) / Q := by positivity
  constructor
  · rw [← div_div, div_le_iff₀ hlog]
    rw [mul_comm (10:ℝ), ← div_div]
    rw [mul_div_assoc] at hl
    linarith [thetaDiff X Q a hx2]
  · rw [← div_div, le_div_iff₀ hlog, mul_div_assoc]
    rw [mul_div_assoc] at h4
    linarith [thetaHigh X Q a hx2]
end LiftTail
