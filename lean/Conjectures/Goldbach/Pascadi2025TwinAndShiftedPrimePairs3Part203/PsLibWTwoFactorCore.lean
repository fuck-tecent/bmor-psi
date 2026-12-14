import Mathlib
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibWRange1
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibWSieveBridge
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.BezoutPhaseIdentity
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.SmoothPoisson
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.ExceptionalModuli

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.TwoFactorCore
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset BigOperators
open scoped FourierTransform ComplexConjugate Classical

namespace WeakChen17693

/-! ### Part 1: Utility Lemmas and Range-1 Character-Sum Bound for `discN` -/

/-- At most 2 primes strictly greater than `R₁` can divide `N` when `1 ≤ N < R₁ ^ 3`. -/
lemma card_primes_gt_dvd_le_two {N R₁ : ℕ} (hN : 1 ≤ N) (hcube : N < R₁ ^ 3)
    (Ip : Finset ℕ) (hIp : ∀ r ∈ Ip, r.Prime ∧ R₁ < r) :
    (Ip.filter (fun r => r ∣ N)).card ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ (Ip.filter (fun r => r ∣ N)).card := by omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq h3
  have hT_pr : ∀ p ∈ T, p.Prime ∧ R₁ < p ∧ p ∣ N := by
    intro p hp
    have hmem := Finset.mem_filter.mp (hT_sub hp)
    exact ⟨(hIp p hmem.1).1, (hIp p hmem.1).2, hmem.2⟩
  have hdvd_prod : (∏ p ∈ T, p) ∣ N := by
    clear hT_card hcube hgt h3
    induction T using Finset.induction with
    | empty => simp
    | insert p s hps ih =>
      rw [Finset.prod_insert hps]
      have hp := hT_pr p (Finset.mem_insert_self p s)
      have hs := ih (fun q hq => hT_sub (Finset.mem_insert_of_mem hq))
        (fun q hq => hT_pr q (Finset.mem_insert_of_mem hq))
      have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
        Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes hp.1 (hT_pr q (Finset.mem_insert_of_mem hq)).1).mpr
            (fun h => hps (h ▸ hq))
      exact hcop.mul_dvd_of_dvd_of_dvd hp.2.2 hs
  have hprod_le : (∏ p ∈ T, p) ≤ N := Nat.le_of_dvd (by omega) hdvd_prod
  have hprod_ge : (R₁ + 1) ^ T.card ≤ ∏ p ∈ T, p := by
    have hreal : (((R₁ + 1) ^ T.card : ℕ) : ℝ) ≤ ((∏ p ∈ T, p : ℕ) : ℝ) := by
      push_cast
      calc ((R₁ : ℝ) + 1) ^ T.card = ∏ _p ∈ T, ((R₁ : ℝ) + 1) := (Finset.prod_const _).symm
        _ ≤ ∏ p ∈ T, (p : ℝ) := SwitchSqrt.prod_le_prod_real T _ _
            (fun _ _ => by positivity) (fun p hp => by exact_mod_cast (hT_pr p hp).2.1)
    exact_mod_cast hreal
  rw [hT_card] at hprod_ge
  have hR_exp : (R₁ + 1) ^ 3 = R₁ ^ 3 + 3 * R₁ ^ 2 + 3 * R₁ + 1 := by ring
  omega

/-- Character expansion bound for `|discN (primeRect I J) N d|` under `Nat.Coprime d N`. -/
lemma abs_discN_primeRect_le_primitive {N d : ℕ} (hd : 1 ≤ d) (hcopN : Nat.Coprime d N)
    (I J : Finset ℕ)
    (hJ_gt : ∀ q ∈ J.filter Nat.Prime, d < q)
    (hI_uniq : ∀ r₁ ∈ I.filter Nat.Prime, ∀ r₂ ∈ I.filter Nat.Prime, r₁ ∣ d → r₂ ∣ d → r₁ = r₂) :
    |discN (SwitchSqrt.primeRect I J) N d| ≤
      (1 / (Nat.totient d : ℝ)) *
        ∑ f ∈ d.divisors.filter (fun f => 2 ≤ f),
          ∑ χ : DirichletCharacter ℂ f,
            if χ.IsPrimitive then
              (‖∑ r ∈ I.filter Nat.Prime, χ (r : ZMod f)‖ + 1) *
                ‖∑ q ∈ J.filter Nat.Prime, χ (q : ZMod f)‖
            else 0 := by
  have hd0 : d ≠ 0 := by omega
  let _ : NeZero d := ⟨hd0⟩
  have huN : IsUnit (N : ZMod d) := (ZMod.isUnit_iff_coprime N d).mpr hcopN.symm
  let Ip := I.filter Nat.Prime
  let Jp := J.filter Nat.Prime
  have hphi_ne : (Nat.totient d : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
  have horth_n : ∀ n : ℕ,
      ((if (n % d) = (N % d) then (1 : ℂ) else 0) -
        (if Nat.Coprime n d then (1 : ℂ) / (Nat.totient d : ℂ) else 0)) =
      (1 / (Nat.totient d : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          χ (N : ZMod d)⁻¹ * χ (n : ZMod d) := by
    intro n
    have hsum_all := DirichletCharacter.sum_char_inv_mul_char_eq ℂ huN (n : ZMod d)
    have hsplit : ∑ χ : DirichletCharacter ℂ d, χ (N : ZMod d)⁻¹ * χ (n : ZMod d) =
        (1 : DirichletCharacter ℂ d) (N : ZMod d)⁻¹ * (1 : DirichletCharacter ℂ d) (n : ZMod d) +
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            χ (N : ZMod d)⁻¹ * χ (n : ZMod d) := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun χ : DirichletCharacter ℂ d => χ (N : ZMod d)⁻¹ * χ (n : ZMod d))
        (Finset.mem_univ (1 : DirichletCharacter ℂ d))
      rw [← h1]
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext χ; simp
    have h1_val :
        (1 : DirichletCharacter ℂ d) (N : ZMod d)⁻¹ * (1 : DirichletCharacter ℂ d) (n : ZMod d) =
        if Nat.Coprime n d then (1 : ℂ) else 0 := by
      have hNinv : IsUnit ((N : ZMod d)⁻¹) :=
        ⟨⟨(N : ZMod d)⁻¹, (N : ZMod d), ZMod.inv_mul_of_unit _ huN, ZMod.mul_inv_of_unit _ huN⟩, rfl⟩
      rw [MulChar.one_apply hNinv, one_mul]
      by_cases hcn : Nat.Coprime n d
      · simp [hcn, MulChar.one_apply ((ZMod.isUnit_iff_coprime n d).mpr hcn)]
      · simp [hcn, MulChar.map_nonunit _ (fun h => hcn ((ZMod.isUnit_iff_coprime n d).mp h))]
    have hmod_iff : ((N : ZMod d) = (n : ZMod d)) ↔ ((n % d) = (N % d)) := by
      rw [eq_comm, ZMod.natCast_eq_natCast_iff']
    simp only [hmod_iff] at hsum_all
    rw [h1_val] at hsplit
    have hsum_ne1 : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          χ (N : ZMod d)⁻¹ * χ (n : ZMod d) =
        (if (n % d) = (N % d) then (Nat.totient d : ℂ) else 0) -
          (if Nat.Coprime n d then (1 : ℂ) else 0) := by
      linear_combination hsum_all - hsplit
    rw [hsum_ne1]
    split_ifs <;> field_simp [hphi_ne] <;> ring
  have hdiscC : (discN (SwitchSqrt.primeRect I J) N d : ℂ) =
      (1 / (Nat.totient d : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          χ (N : ZMod d)⁻¹ * (∑ r ∈ Ip, χ (r : ZMod d)) * (∑ q ∈ Jp, χ (q : ZMod d)) := by
    have h1 : (discN (SwitchSqrt.primeRect I J) N d : ℂ) =
        ∑ v ∈ SwitchSqrt.primeRect I J,
          ((if ((v.1 * v.2) % d) = (N % d) then (1 : ℂ) else 0) -
            (if Nat.Coprime (v.1 * v.2) d then (1 : ℂ) / (Nat.totient d : ℂ) else 0)) := by
      unfold discN
      push_cast
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_div]
      ring
    rw [h1]
    simp_rw [horth_n]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro χ _
    change ∑ v ∈ Ip ×ˢ Jp, χ (N : ZMod d)⁻¹ * χ ((v.1 * v.2 : ℕ) : ZMod d) = _
    rw [Finset.sum_product]
    simp_rw [Nat.cast_mul, map_mul]
    rw [Finset.mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hnorm_disc : |discN (SwitchSqrt.primeRect I J) N d| ≤
      (1 / (Nat.totient d : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          ‖∑ r ∈ Ip, χ (r : ZMod d)‖ * ‖∑ q ∈ Jp, χ (q : ZMod d)‖ := by
    have h0 : |discN (SwitchSqrt.primeRect I J) N d| =
        ‖(discN (SwitchSqrt.primeRect I J) N d : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h0, hdiscC, norm_mul]
    have hphi_norm : ‖(1 : ℂ) / (Nat.totient d : ℂ)‖ = 1 / (Nat.totient d : ℝ) := by
      rw [one_div, norm_inv, Complex.norm_natCast, one_div]
    rw [hphi_norm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro χ _
    rw [norm_mul, norm_mul]
    have hNn : ‖χ (N : ZMod d)⁻¹‖ ≤ 1 := χ.norm_le_one _
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hNn) (norm_nonneg _)
  have hgroup : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
        ‖∑ r ∈ Ip, χ (r : ZMod d)‖ * ‖∑ q ∈ Jp, χ (q : ZMod d)‖ ≤
      ∑ f ∈ d.divisors.filter (fun f => 2 ≤ f),
        ∑ χ : DirichletCharacter ℂ f,
          if χ.IsPrimitive then
            (‖∑ r ∈ Ip, χ (r : ZMod f)‖ + 1) * ‖∑ q ∈ Jp, χ (q : ZMod f)‖
          else 0 := by
    have hmaps : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
        χ.conductor ∈ d.divisors.filter (fun f => 2 ≤ f) := by
      intro χ hχ
      have hne1 : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
      have hdvd : χ.conductor ∣ d := χ.conductor_dvd_level
      have _hpos : 0 < χ.conductor := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hne1c : χ.conductor ≠ 1 := by
        intro hc1
        apply hne1
        have heq := χ.changeLevel_primitiveCharacter
        have hp1 : χ.primitiveCharacter = 1 := by
          have _hsub : Subsingleton (DirichletCharacter ℂ χ.conductor) := by
            rw [hc1]; infer_instance
          exact Subsingleton.elim _ _
        rw [← heq, hp1, map_one]
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hd0⟩, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_le_sum
    intro f hf
    have hfdvd : f ∣ d := (Nat.mem_divisors.mp (Finset.mem_filter.mp hf).1).1
    have hf0 : f ≠ 0 := by have := (Finset.mem_filter.mp hf).2; omega
    let _ : NeZero f := ⟨hf0⟩
    let fib := (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).filter
      (fun χ => χ.conductor = f)
    let primF := Finset.univ.filter (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive)
    have hprim_eq : (∑ ψ : DirichletCharacter ℂ f,
        if ψ.IsPrimitive then
          (‖∑ r ∈ Ip, ψ (r : ZMod f)‖ + 1) * ‖∑ q ∈ Jp, ψ (q : ZMod f)‖
        else 0) =
        ∑ ψ ∈ primF, (‖∑ r ∈ Ip, ψ (r : ZMod f)‖ + 1) * ‖∑ q ∈ Jp, ψ (q : ZMod f)‖ := by
      rw [Finset.sum_filter]
    rw [hprim_eq]
    have hinj : ∀ χ ∈ fib, ∃ ψ ∈ primF, DirichletCharacter.changeLevel hfdvd ψ = χ := by
      intro χ hχ
      have hcf : χ.conductor = f := (Finset.mem_filter.mp hχ).2
      let ψ : DirichletCharacter ℂ f := hcf ▸ χ.primitiveCharacter
      have hψp : ψ.IsPrimitive := by
        subst hcf
        exact χ.primitiveCharacter_isPrimitive
      have hψeq : DirichletCharacter.changeLevel hfdvd ψ = χ := by
        subst hcf
        exact χ.changeLevel_primitiveCharacter
      exact ⟨ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψp⟩, hψeq⟩
    have hfib_sub : fib ⊆ primF.image (DirichletCharacter.changeLevel hfdvd) := by
      intro χ hχ
      obtain ⟨ψ, hψ, hψeq⟩ := hinj χ hχ
      exact Finset.mem_image.mpr ⟨ψ, hψ, hψeq⟩
    calc ∑ χ ∈ fib, ‖∑ r ∈ Ip, χ (r : ZMod d)‖ * ‖∑ q ∈ Jp, χ (q : ZMod d)‖
        ≤ ∑ χ ∈ primF.image (DirichletCharacter.changeLevel hfdvd),
            ‖∑ r ∈ Ip, χ (r : ZMod d)‖ * ‖∑ q ∈ Jp, χ (q : ZMod d)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hfib_sub (fun _ _ _ => by positivity)
      _ = ∑ ψ ∈ primF,
            ‖∑ r ∈ Ip, (DirichletCharacter.changeLevel hfdvd ψ) (r : ZMod d)‖ *
              ‖∑ q ∈ Jp, (DirichletCharacter.changeLevel hfdvd ψ) (q : ZMod d)‖ := by
          rw [Finset.sum_image]
          intro ψ₁ _ ψ₂ _ heq
          exact DirichletCharacter.changeLevel_injective hfdvd heq
      _ ≤ ∑ ψ ∈ primF,
            (‖∑ r ∈ Ip, ψ (r : ZMod f)‖ + 1) * ‖∑ q ∈ Jp, ψ (q : ZMod f)‖ := by
          apply Finset.sum_le_sum
          intro ψ _
          have hq_eq : ∑ q ∈ Jp, (DirichletCharacter.changeLevel hfdvd ψ) (q : ZMod d) =
              ∑ q ∈ Jp, ψ (q : ZMod f) := by
            apply Finset.sum_congr rfl
            intro q hq
            have hqpr : q.Prime := (Finset.mem_filter.mp hq).2
            have hqgt : d < q := hJ_gt q hq
            have hcop : Nat.Coprime q d :=
              hqpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hqgt)
            simpa only [Int.cast_natCast] using
              DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hfdvd
                (Nat.isCoprime_iff_coprime.mpr hcop)
          have hr_le : ‖∑ r ∈ Ip, (DirichletCharacter.changeLevel hfdvd ψ) (r : ZMod d)‖ ≤
              ‖∑ r ∈ Ip, ψ (r : ZMod f)‖ + 1 :=
            SwitchSqrt.prime_char_sum_changeLevel_le_add_one hfdvd ψ Ip
              (fun r hr => (Finset.mem_filter.mp hr).2) hI_uniq
          rw [hq_eq]
          exact mul_le_mul_of_nonneg_right hr_le (norm_nonneg _)
  dsimp only [Ip, Jp] at hnorm_disc hgroup
  exact hnorm_disc.trans (mul_le_mul_of_nonneg_left hgroup (by positivity))

private lemma sum_biUnion_le_sum_real {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s'.biUnion t, f b ≤
        (∑ b ∈ t a, f b) + (∑ b ∈ s'.biUnion t, f b) := by
      rw [← Finset.sum_union_inter]
      linarith [Finset.sum_nonneg (fun b (_ : b ∈ t a ∩ s'.biUnion t) => hf b)]
    linarith

/-- Divisor-power weighted Range-1 bound for `discN` on a prime rectangle. -/
theorem range1_weighted_discN_rect_bound (k : ℕ) :
    ∃ C_τ : ℝ, 0 < C_τ ∧
    ∀ (N M₀ F₀ R₁ R₂ Q₁ Q₂ : ℕ) (Msw : ℝ),
      2 ≤ F₀ → F₀ ≤ M₀ → R₁ < R₂ → Q₁ < Q₂ →
      M₀ < Q₁ → M₀ < R₁ ^ 2 → 0 ≤ Msw →
      (∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
        2 ≤ f → f ≤ F₀ → χ.IsPrimitive →
        ‖∑ q ∈ (Finset.Ioc Q₁ Q₂).filter Nat.Prime, χ (q : ZMod f)‖ ≤ Msw) →
      ∑ d ∈ (Finset.Icc 1 M₀).filter (fun d => Odd d ∧ Nat.Coprime d N),
          ((d.divisors.card : ℝ) ^ k) *
            |discN (SwitchSqrt.primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) N d| ≤
        C_τ * (1 + Real.log (M₀ : ℝ)) ^ (2 ^ k + 2) *
          ((F₀ : ℝ) ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw +
            ((Nat.log 2 M₀ + 1 : ℕ) : ℝ) *
              (8 * ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) /
                  (F₀ : ℝ) ^ (999 / 1000 : ℝ) +
                8 * (M₀ : ℝ) ^ (1 / 1000 : ℝ) *
                  ((M₀ : ℝ) * Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) +
                    ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
                    ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) +
                    (M₀ : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
                    ((Q₂ - Q₁ : ℕ) : ℝ)))) := by
  obtain ⟨C₀, hC₀, hτ_bd⟩ :=
    ExceptionalModuli.divisors_card_pow_le_rpow k (ε := (1 / 1000 : ℝ)) (by norm_num)
  refine ⟨4 * C₀, by positivity, ?_⟩
  intro N M₀ F₀ R₁ R₂ Q₁ Q₂ Msw hF₀ hFM hR hQ hQ_gt hR_sq hMsw0 hsw
  set Ip := (Finset.Ioc R₁ R₂).filter Nat.Prime
  set Jp := (Finset.Ioc Q₁ Q₂).filter Nat.Prime
  have hM₀ : 1 ≤ M₀ := by omega
  let G (f : ℕ) : ℝ :=
    ∑ χ : DirichletCharacter ℂ f,
      if χ.IsPrimitive then
        (‖∑ r ∈ Ip, χ (r : ZMod f)‖ + 1) * ‖∑ q ∈ Jp, χ (q : ZMod f)‖
      else 0
  have hG_nn : ∀ f, 0 ≤ G f := fun f =>
    Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
  let Dall := (Finset.Icc 1 M₀).filter (fun d => Odd d ∧ Nat.Coprime d N)
  have hstep1 : ∑ d ∈ Dall,
        ((d.divisors.card : ℝ) ^ k) *
          |discN (SwitchSqrt.primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) N d| ≤
      ∑ f ∈ Finset.Icc 2 M₀,
        (∑ m ∈ Finset.Icc 1 (M₀ / f),
          (((f * m).divisors.card : ℝ) ^ k) / (Nat.totient (f * m) : ℝ)) * G f := by
    have hper : ∀ d ∈ Dall,
        ((d.divisors.card : ℝ) ^ k) *
          |discN (SwitchSqrt.primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) N d| ≤
          (((d.divisors.card : ℝ) ^ k) / (Nat.totient d : ℝ)) *
            ∑ f ∈ d.divisors.filter (fun f => 2 ≤ f), G f := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have _hdM : d ≤ M₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      have hcopN : Nat.Coprime d N := (Finset.mem_filter.mp hd).2.2
      have habs : |discN (SwitchSqrt.primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) N d| ≤
          (1 / (Nat.totient d : ℝ)) * ∑ f ∈ d.divisors.filter (fun f => 2 ≤ f), G f := by
        dsimp only [G, Ip, Jp]
        exact abs_discN_primeRect_le_primitive hd1 hcopN (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)
          (fun q hq => by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1; omega)
          (fun r₁ hr₁ r₂ hr₂ h1 h2 => by
            by_contra hne
            have hp1 : r₁.Prime := (Finset.mem_filter.mp hr₁).2
            have hp2 : r₂.Prime := (Finset.mem_filter.mp hr₂).2
            have hcop : Nat.Coprime r₁ r₂ := (Nat.coprime_primes hp1 hp2).mpr hne
            have hmul_dvd : r₁ * r₂ ∣ d := hcop.mul_dvd_of_dvd_of_dvd h1 h2
            have _hle : r₁ * r₂ ≤ d := Nat.le_of_dvd (by omega) hmul_dvd
            have hgt1 : R₁ < r₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₁).1).1
            have hgt2 : R₁ < r₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₂).1).1
            have _hsq : R₁ ^ 2 < r₁ * r₂ := by rw [sq]; exact Nat.mul_lt_mul'' hgt1 hgt2
            omega)
      calc ((d.divisors.card : ℝ) ^ k) *
              |discN (SwitchSqrt.primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) N d|
          ≤ ((d.divisors.card : ℝ) ^ k) *
              ((1 / (Nat.totient d : ℝ)) * ∑ f ∈ d.divisors.filter (fun f => 2 ≤ f), G f) :=
            mul_le_mul_of_nonneg_left habs (by positivity)
        _ = (((d.divisors.card : ℝ) ^ k) / (Nat.totient d : ℝ)) *
              ∑ f ∈ d.divisors.filter (fun f => 2 ≤ f), G f := by ring
    calc ∑ d ∈ Dall,
            ((d.divisors.card : ℝ) ^ k) *
              |discN (SwitchSqrt.primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) N d|
        ≤ ∑ d ∈ Dall,
            (((d.divisors.card : ℝ) ^ k) / (Nat.totient d : ℝ)) *
              ∑ f ∈ d.divisors.filter (fun f => 2 ≤ f), G f :=
          Finset.sum_le_sum hper
      _ ≤ ∑ d ∈ Finset.Icc 1 M₀,
            ∑ f ∈ Finset.Icc 2 M₀,
              if f ∣ d then (((d.divisors.card : ℝ) ^ k) / (Nat.totient d : ℝ)) * G f else 0 := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg (fun f _ => hG_nn f)))).trans ?_
          apply Finset.sum_le_sum
          intro d hd
          have _hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hdM : d ≤ M₀ := (Finset.mem_Icc.mp hd).2
          rw [Finset.mul_sum, ← Finset.sum_filter]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro f hf
            have hdvd : f ∣ d := (Nat.mem_divisors.mp (Finset.mem_filter.mp hf).1).1
            have hf2 : 2 ≤ f := (Finset.mem_filter.mp hf).2
            have hfM : f ≤ M₀ := (Nat.le_of_dvd (by omega) hdvd).trans hdM
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hf2, hfM⟩, hdvd⟩
          · intro f _ _; exact mul_nonneg (by positivity) (hG_nn f)
      _ = ∑ f ∈ Finset.Icc 2 M₀,
            ∑ d ∈ Finset.Icc 1 M₀,
              if f ∣ d then (((d.divisors.card : ℝ) ^ k) / (Nat.totient d : ℝ)) * G f else 0 :=
          Finset.sum_comm
      _ = ∑ f ∈ Finset.Icc 2 M₀,
            (∑ m ∈ Finset.Icc 1 (M₀ / f),
              (((f * m).divisors.card : ℝ) ^ k) / (Nat.totient (f * m) : ℝ)) * G f := by
          apply Finset.sum_congr rfl
          intro f hf
          have hf2 : 2 ≤ f := (Finset.mem_Icc.mp hf).1
          rw [← Finset.sum_filter, ← Finset.sum_mul]
          congr 1
          refine Finset.sum_bij (fun d _ => d / f) ?_ ?_ ?_ ?_
          · intro d hd
            have _hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
            have hdM : d ≤ M₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
            have hfd : f ∣ d := (Finset.mem_filter.mp hd).2
            exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hfd) (by omega),
              Nat.div_le_div_right hdM⟩
          · intro d₁ hd₁ d₂ hd₂ heq
            rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hd₁).2,
                ← Nat.mul_div_cancel' (Finset.mem_filter.mp hd₂).2, heq]
          · intro m hm
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hmM : m ≤ M₀ / f := (Finset.mem_Icc.mp hm).2
            refine ⟨f * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, dvd_mul_right f m⟩,
              Nat.mul_div_cancel_left m (by omega)⟩
            exact (Nat.mul_le_mul_left f hmM).trans (Nat.mul_div_le M₀ f)
          · intro d hd
            rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2]
  have _hlogM_nn : 0 ≤ Real.log (M₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hM₀)
  have hcoeff : ∀ f ∈ Finset.Icc 2 M₀,
      ∑ m ∈ Finset.Icc 1 (M₀ / f),
        (((f * m).divisors.card : ℝ) ^ k) / (Nat.totient (f * m) : ℝ) ≤
        (4 * C₀ * (1 + Real.log (M₀ : ℝ)) ^ (2 ^ k + 2)) *
          ((f : ℝ) ^ (1 / 1000 : ℝ) * (1 / (f : ℝ))) := by
    intro f hf
    have hf2 : 2 ≤ f := (Finset.mem_Icc.mp hf).1
    have hfM : f ≤ M₀ := (Finset.mem_Icc.mp hf).2
    have hqf_le : M₀ / f ≤ M₀ := Nat.div_le_self M₀ f
    have hphi_f_pos : (0 : ℝ) < (Nat.totient f : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hfpos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
    have hinv_f : (1 : ℝ) / (Nat.totient f : ℝ) ≤
        2 * (1 + Real.log (M₀ : ℝ)) * (1 / (f : ℝ)) := by
      have h1 := ExceptionalModuli.div_totient_le_two_mul_one_add_log f (by omega)
      have h2 : Real.log (f : ℝ) ≤ Real.log (M₀ : ℝ) := Real.log_le_log hfpos (by exact_mod_cast hfM)
      calc (1 : ℝ) / (Nat.totient f : ℝ)
          = ((f : ℝ) / (Nat.totient f : ℝ)) * (1 / (f : ℝ)) := by field_simp [hfpos.ne']
        _ ≤ (2 * (1 + Real.log (M₀ : ℝ))) * (1 / (f : ℝ)) := by gcongr; linarith
    have hτ_f : ((f.divisors.card : ℝ) ^ k) ≤ C₀ * (f : ℝ) ^ (1 / 1000 : ℝ) :=
      hτ_bd f (by omega)
    have hm_sum : ∑ m ∈ Finset.Icc 1 (M₀ / f),
          ((m.divisors.card : ℝ) ^ k) / (Nat.totient m : ℝ) ≤
        2 * (1 + Real.log (M₀ : ℝ)) ^ (2 ^ k + 1) := by
      calc ∑ m ∈ Finset.Icc 1 (M₀ / f), ((m.divisors.card : ℝ) ^ k) / (Nat.totient m : ℝ)
          ≤ ∑ m ∈ Finset.Icc 1 M₀, ((m.divisors.card : ℝ) ^ k) / (Nat.totient m : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hqf_le)
              (fun _ _ _ => by positivity)
        _ ≤ 2 * (1 + Real.log (M₀ : ℝ)) ^ (2 ^ k + 1) :=
            ExceptionalModuli.sum_divisors_pow_div_totient_le k M₀ hM₀
    calc ∑ m ∈ Finset.Icc 1 (M₀ / f),
            (((f * m).divisors.card : ℝ) ^ k) / (Nat.totient (f * m) : ℝ)
        ≤ ∑ m ∈ Finset.Icc 1 (M₀ / f),
            (((f.divisors.card : ℝ) ^ k) * ((1 : ℝ) / (Nat.totient f : ℝ))) *
              (((m.divisors.card : ℝ) ^ k) / (Nat.totient m : ℝ)) := by
          apply Finset.sum_le_sum
          intro m hm
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hpm : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
          have hge_phi : (Nat.totient f : ℝ) * (Nat.totient m : ℝ) ≤ (Nat.totient (f * m) : ℝ) := by
            exact_mod_cast ExceptionalModuli.totient_mul_ge f m
          have hle_tau : ((f * m).divisors.card : ℝ) ^ k ≤
              ((f.divisors.card : ℝ) ^ k) * ((m.divisors.card : ℝ) ^ k) := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _)
              (by exact_mod_cast ExceptionalModuli.divisors_card_mul_le f m) k
          calc (((f * m).divisors.card : ℝ) ^ k) / (Nat.totient (f * m) : ℝ)
              ≤ (((f.divisors.card : ℝ) ^ k) * ((m.divisors.card : ℝ) ^ k)) /
                  ((Nat.totient f : ℝ) * (Nat.totient m : ℝ)) :=
                div_le_div₀ (by positivity) hle_tau (mul_pos hphi_f_pos hpm) hge_phi
            _ = (((f.divisors.card : ℝ) ^ k) * ((1 : ℝ) / (Nat.totient f : ℝ))) *
                  (((m.divisors.card : ℝ) ^ k) / (Nat.totient m : ℝ)) := by ring
      _ = (((f.divisors.card : ℝ) ^ k) * ((1 : ℝ) / (Nat.totient f : ℝ))) *
            ∑ m ∈ Finset.Icc 1 (M₀ / f), ((m.divisors.card : ℝ) ^ k) / (Nat.totient m : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ ((C₀ * (f : ℝ) ^ (1 / 1000 : ℝ)) * (2 * (1 + Real.log (M₀ : ℝ)) * (1 / (f : ℝ)))) *
            (2 * (1 + Real.log (M₀ : ℝ)) ^ (2 ^ k + 1)) := by
          apply mul_le_mul (mul_le_mul hτ_f hinv_f (by positivity) (by positivity)) hm_sum
            (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
      _ = (4 * C₀ * (1 + Real.log (M₀ : ℝ)) ^ (2 ^ k + 2)) *
            ((f : ℝ) ^ (1 / 1000 : ℝ) * (1 / (f : ℝ))) := by
          rw [pow_succ]
          ring
  have hsplit : ∑ f ∈ Finset.Icc 2 M₀, (f : ℝ) ^ (1 / 1000 : ℝ) * (1 / (f : ℝ)) * G f =
      (∑ f ∈ Finset.Icc 2 F₀, (f : ℝ) ^ (1 / 1000 : ℝ) * (1 / (f : ℝ)) * G f) +
      (∑ f ∈ Finset.Ioc F₀ M₀, (f : ℝ) ^ (1 / 1000 : ℝ) * (1 / (f : ℝ)) * G f) := by
    have hu : Finset.Icc 2 M₀ = Finset.Icc 2 F₀ ∪ Finset.Ioc F₀ M₀ := by
      ext f; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hd : Disjoint (Finset.Icc 2 F₀) (Finset.Ioc F₀ M₀) := by
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      have := (Finset.mem_Icc.mp hf1).2
      have := (Finset.mem_Ioc.mp hf2).1
      omega
    rw [hu, Finset.sum_union hd]
  have hsmall : ∑ f ∈ Finset.Icc 2 F₀, (f : ℝ) ^ (1 / 1000 : ℝ) * (1 / (f : ℝ)) * G f ≤
      (F₀ : ℝ) ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw := by
    have hper_f : ∀ f ∈ Finset.Icc 2 F₀,
        (f : ℝ) ^ (1 / 1000 : ℝ) * (1 / (f : ℝ)) * G f ≤
          (F₀ : ℝ) * (((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw := by
      intro f hf
      have hf2 : 2 ≤ f := (Finset.mem_Icc.mp hf).1
      have hfF : f ≤ F₀ := (Finset.mem_Icc.mp hf).2
      have hf0 : f ≠ 0 := by omega
      let _ : NeZero f := ⟨hf0⟩
      have hfpos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
      have hfrpow : (f : ℝ) ^ (1 / 1000 : ℝ) ≤ (F₀ : ℝ) := by
        calc (f : ℝ) ^ (1 / 1000 : ℝ)
            ≤ (f : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ f)) (by norm_num)
          _ = (f : ℝ) := Real.rpow_one _
          _ ≤ (F₀ : ℝ) := by exact_mod_cast hfF
      have hG_le : G f ≤ (f : ℝ) * ((((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw) := by
        dsimp only [G]
        calc (∑ χ : DirichletCharacter ℂ f,
                if χ.IsPrimitive then
                  (‖∑ r ∈ Ip, χ (r : ZMod f)‖ + 1) * ‖∑ q ∈ Jp, χ (q : ZMod f)‖
                else 0)
            ≤ ∑ _χ : DirichletCharacter ℂ f, ((((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw) := by
              apply Finset.sum_le_sum
              intro χ _
              split_ifs with hp
              · have hI : ‖∑ r ∈ Ip, χ (r : ZMod f)‖ ≤ ((R₂ - R₁ : ℕ) : ℝ) := by
                  calc ‖∑ r ∈ Ip, χ (r : ZMod f)‖
                      ≤ ∑ r ∈ Ip, ‖χ (r : ZMod f)‖ := norm_sum_le _ _
                    _ ≤ ∑ _r ∈ Ip, (1 : ℝ) := Finset.sum_le_sum (fun r _ => χ.norm_le_one _)
                    _ = (Ip.card : ℝ) := by simp
                    _ ≤ ((Finset.Ioc R₁ R₂).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
                    _ = ((R₂ - R₁ : ℕ) : ℝ) := by simp [Nat.card_Ioc]
                have hJ := hsw f χ hf2 hfF hp
                exact mul_le_mul (by linarith) hJ (norm_nonneg _) (by positivity)
              · positivity
          _ = (Nat.totient f : ℝ) * ((((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              rw [← Nat.card_eq_fintype_card,
                DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
          _ ≤ (f : ℝ) * ((((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le f) (by positivity)
      calc (f : ℝ) ^ (1 / 1000 : ℝ) * (1 / (f : ℝ)) * G f
          = (f : ℝ) ^ (1 / 1000 : ℝ) * ((1 / (f : ℝ)) * G f) := by ring
        _ ≤ (F₀ : ℝ) * ((1 / (f : ℝ)) * ((f : ℝ) * ((((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw))) := by
            apply mul_le_mul hfrpow (mul_le_mul_of_nonneg_left hG_le (by positivity))
              (by positivity) (by positivity)
        _ = (F₀ : ℝ) * (((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw := by field_simp [hfpos.ne']
    calc ∑ f ∈ Finset.Icc 2 F₀, (f : ℝ) ^ (1 / 1000 : ℝ) * (1 / (f : ℝ)) * G f
        ≤ ∑ _f ∈ Finset.Icc 2 F₀, ((F₀ : ℝ) * (((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw) :=
          Finset.sum_le_sum hper_f
      _ = (((Finset.Icc 2 F₀).card : ℕ) : ℝ) * ((F₀ : ℝ) * (((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (F₀ : ℝ) * ((F₀ : ℝ) * (((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hcard : (Finset.Icc 2 F₀).card ≤ F₀ := by simp only [Nat.card_Icc]; omega
          exact_mod_cast hcard
      _ = (F₀ : ℝ) ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw := by ring
  have hlarge : ∑ f ∈ Finset.Ioc F₀ M₀, (f : ℝ) ^ (1 / 1000 : ℝ) * (1 / (f : ℝ)) * G f ≤
      ((Nat.log 2 M₀ + 1 : ℕ) : ℝ) *
        (8 * ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) / (F₀ : ℝ) ^ (999 / 1000 : ℝ) +
          8 * (M₀ : ℝ) ^ (1 / 1000 : ℝ) *
            ((M₀ : ℝ) * Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) +
              ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
              ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) +
              (M₀ : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
              ((Q₂ - Q₁ : ℕ) : ℝ))) := by
    have hcov : Finset.Ioc F₀ M₀ ⊆
        ((Finset.range (Nat.log 2 M₀ + 1)).filter (fun j => 2 ^ j * F₀ ≤ M₀)).biUnion
          (fun j => Finset.Ioc (2 ^ j * F₀) (2 * (2 ^ j * F₀))) := by
      intro f hf
      have hf1 : F₀ < f := (Finset.mem_Ioc.mp hf).1
      have hf2 : f ≤ M₀ := (Finset.mem_Ioc.mp hf).2
      let j := Nat.log 2 ((f - 1) / F₀)
      have hq_ne : (f - 1) / F₀ ≠ 0 := (Nat.div_pos (by omega) (by omega)).ne'
      have hj_le : j ≤ Nat.log 2 M₀ :=
        Nat.log_mono_right ((Nat.div_le_self (f - 1) F₀).trans (by omega))
      have hlo : 2 ^ j ≤ (f - 1) / F₀ := Nat.pow_log_le_self 2 hq_ne
      have hhi : (f - 1) / F₀ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have h2jF : 2 ^ j * F₀ < f := by
        have h1 : 2 ^ j * F₀ ≤ ((f - 1) / F₀) * F₀ := Nat.mul_le_mul_right F₀ hlo
        have h2 : ((f - 1) / F₀) * F₀ ≤ f - 1 := Nat.div_mul_le_self (f - 1) F₀
        omega
      refine Finset.mem_biUnion.mpr ⟨j,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩,
        Finset.mem_Ioc.mpr ⟨h2jF, ?_⟩⟩
      have h1 : (f - 1) / F₀ + 1 ≤ 2 ^ (j + 1) := by omega
      have h2 : f - 1 < ((f - 1) / F₀ + 1) * F₀ := by
        have := Nat.div_add_mod (f - 1) F₀
        have := Nat.mod_lt (f - 1) (by omega : 0 < F₀)
        rw [add_mul, one_mul, mul_comm F₀] at *
        omega
      have h3 : ((f - 1) / F₀ + 1) * F₀ ≤ 2 ^ (j + 1) * F₀ := Nat.mul_le_mul_right F₀ h1
      have h4 : 2 ^ (j + 1) * F₀ = 2 * (2 ^ j * F₀) := by ring
      omega
    have hdyad : ∀ j ∈ (Finset.range (Nat.log 2 M₀ + 1)).filter (fun j => 2 ^ j * F₀ ≤ M₀),
        ∑ f ∈ Finset.Ioc (2 ^ j * F₀) (2 * (2 ^ j * F₀)),
            (f : ℝ) ^ (1 / 1000 : ℝ) * (1 / (f : ℝ)) * G f ≤
          8 * ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) / (F₀ : ℝ) ^ (999 / 1000 : ℝ) +
          8 * (M₀ : ℝ) ^ (1 / 1000 : ℝ) *
            ((M₀ : ℝ) * Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) +
              ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
              ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) +
              (M₀ : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
              ((Q₂ - Q₁ : ℕ) : ℝ)) := by
      intro j hj
      set F := 2 ^ j * F₀
      have hF1 : 1 ≤ F := Nat.mul_pos Nat.one_le_two_pow (by omega)
      have hFF0 : (F₀ : ℝ) ≤ (F : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left F₀ Nat.one_le_two_pow
      have hFM0 : (F : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hj).2
      have hFpos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hF1
      have hF0pos : (0 : ℝ) < (F₀ : ℝ) := by exact_mod_cast (by omega : 0 < F₀)
      have hpull : ∑ f ∈ Finset.Ioc F (2 * F), (f : ℝ) ^ (1 / 1000 : ℝ) * (1 / (f : ℝ)) * G f ≤
          (2 * (F : ℝ) ^ (1 / 1000 : ℝ)) *
            ∑ f ∈ Finset.Ioc F (2 * F), (1 / (f : ℝ)) * G f := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro f hf
        have hf_hi : (f : ℝ) ≤ 2 * (F : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hf).2
        have h2rpow : (2 : ℝ) ^ (1 / 1000 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (1 / 1000 : ℝ)
              ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        have hfr : (f : ℝ) ^ (1 / 1000 : ℝ) ≤ 2 * (F : ℝ) ^ (1 / 1000 : ℝ) := by
          calc (f : ℝ) ^ (1 / 1000 : ℝ)
              ≤ (2 * (F : ℝ)) ^ (1 / 1000 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg f) hf_hi (by norm_num)
            _ = (2 : ℝ) ^ (1 / 1000 : ℝ) * (F : ℝ) ^ (1 / 1000 : ℝ) :=
                Real.mul_rpow (by norm_num) hFpos.le
            _ ≤ 2 * (F : ℝ) ^ (1 / 1000 : ℝ) :=
                mul_le_mul_of_nonneg_right h2rpow (by positivity)
        calc (f : ℝ) ^ (1 / 1000 : ℝ) * (1 / (f : ℝ)) * G f
            = (f : ℝ) ^ (1 / 1000 : ℝ) * ((1 / (f : ℝ)) * G f) := by ring
          _ ≤ (2 * (F : ℝ) ^ (1 / 1000 : ℝ)) * ((1 / (f : ℝ)) * G f) :=
              mul_le_mul_of_nonneg_right hfr (mul_nonneg (by positivity) (hG_nn f))
      have hbd := SwitchSqrt.dyadic_large_sieve_bilinear_bound F R₁ R₂ Q₁ Q₂ hF1 hR.le hQ.le
      set A := ((R₂ - R₁ : ℕ) : ℝ)
      set B := ((Q₂ - Q₁ : ℕ) : ℝ)
      have hA0 : 0 ≤ A := Nat.cast_nonneg _
      have hB0 : 0 ≤ B := Nat.cast_nonneg _
      have hsqA : Real.sqrt ((4 * A + 4 * (F : ℝ) ^ 2) * A) ≤ 2 * A + 2 * (F : ℝ) * Real.sqrt A := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        calc (4 * A + 4 * (F : ℝ) ^ 2) * A
            = 4 * A ^ 2 + 4 * (F : ℝ) ^ 2 * (Real.sqrt A) ^ 2 := by rw [Real.sq_sqrt hA0]; ring
          _ ≤ 4 * A ^ 2 + 8 * A * (F : ℝ) * Real.sqrt A + 4 * (F : ℝ) ^ 2 * (Real.sqrt A) ^ 2 := by
              have : 0 ≤ 8 * A * (F : ℝ) * Real.sqrt A := by positivity
              linarith
          _ = (2 * A + 2 * (F : ℝ) * Real.sqrt A) ^ 2 := by ring
      have hsqB : Real.sqrt ((4 * B + 4 * (F : ℝ) ^ 2) * B) ≤ 2 * B + 2 * (F : ℝ) * Real.sqrt B := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        calc (4 * B + 4 * (F : ℝ) ^ 2) * B
            = 4 * B ^ 2 + 4 * (F : ℝ) ^ 2 * (Real.sqrt B) ^ 2 := by rw [Real.sq_sqrt hB0]; ring
          _ ≤ 4 * B ^ 2 + 8 * B * (F : ℝ) * Real.sqrt B + 4 * (F : ℝ) ^ 2 * (Real.sqrt B) ^ 2 := by
              have : 0 ≤ 8 * B * (F : ℝ) * Real.sqrt B := by positivity
              linarith
          _ = (2 * B + 2 * (F : ℝ) * Real.sqrt B) ^ 2 := by ring
      have hprod : (1 / (F : ℝ)) * (Real.sqrt ((4 * A + 4 * (F : ℝ) ^ 2) * A) + 2 * (F : ℝ)) *
            Real.sqrt ((4 * B + 4 * (F : ℝ) ^ 2) * B) ≤
          4 * A * B / (F : ℝ) + 4 * (F : ℝ) * Real.sqrt (A * B) +
          4 * A * Real.sqrt B + 4 * B * Real.sqrt A +
          4 * (F : ℝ) * Real.sqrt B + 4 * B := by
        have h1 : Real.sqrt ((4 * A + 4 * (F : ℝ) ^ 2) * A) + 2 * (F : ℝ) ≤
            2 * A + 2 * (F : ℝ) * Real.sqrt A + 2 * (F : ℝ) := by linarith
        have h2 : (1 / (F : ℝ)) * (Real.sqrt ((4 * A + 4 * (F : ℝ) ^ 2) * A) + 2 * (F : ℝ)) *
              Real.sqrt ((4 * B + 4 * (F : ℝ) ^ 2) * B) ≤
            (1 / (F : ℝ)) * (2 * A + 2 * (F : ℝ) * Real.sqrt A + 2 * (F : ℝ)) *
              (2 * B + 2 * (F : ℝ) * Real.sqrt B) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hsqB
            (Real.sqrt_nonneg _) (by positivity)
        have hsqrtAB : Real.sqrt A * Real.sqrt B = Real.sqrt (A * B) := (Real.sqrt_mul hA0 B).symm
        have hexp : (1 / (F : ℝ)) * (2 * A + 2 * (F : ℝ) * Real.sqrt A + 2 * (F : ℝ)) *
              (2 * B + 2 * (F : ℝ) * Real.sqrt B) =
            4 * A * B / (F : ℝ) + 4 * (F : ℝ) * (Real.sqrt A * Real.sqrt B) +
            4 * A * Real.sqrt B + 4 * B * Real.sqrt A +
            4 * (F : ℝ) * Real.sqrt B + 4 * B := by
          field_simp [hFpos.ne']; ring
        rwa [hexp, hsqrtAB] at h2
      have hFrpow_div : (F : ℝ) ^ (1 / 1000 : ℝ) / (F : ℝ) =
          1 / (F : ℝ) ^ (999 / 1000 : ℝ) := by
        have hsum : (F : ℝ) ^ (1 / 1000 : ℝ) * (F : ℝ) ^ (999 / 1000 : ℝ) = (F : ℝ) := by
          rw [← Real.rpow_add hFpos]; norm_num
        have hpos999 : 0 < (F : ℝ) ^ (999 / 1000 : ℝ) := Real.rpow_pos_of_pos hFpos _
        rw [div_eq_iff hFpos.ne']
        symm
        calc 1 / (F : ℝ) ^ (999 / 1000 : ℝ) * (F : ℝ)
            = 1 / (F : ℝ) ^ (999 / 1000 : ℝ) *
                ((F : ℝ) ^ (1 / 1000 : ℝ) * (F : ℝ) ^ (999 / 1000 : ℝ)) := by rw [hsum]
          _ = (F : ℝ) ^ (1 / 1000 : ℝ) := by field_simp [hpos999.ne']
      have h999_le : (F₀ : ℝ) ^ (999 / 1000 : ℝ) ≤ (F : ℝ) ^ (999 / 1000 : ℝ) :=
        Real.rpow_le_rpow hF0pos.le hFF0 (by norm_num)
      have h1000_le : (F : ℝ) ^ (1 / 1000 : ℝ) ≤ (M₀ : ℝ) ^ (1 / 1000 : ℝ) :=
        Real.rpow_le_rpow hFpos.le hFM0 (by norm_num)
      have hterm1 : (2 * (F : ℝ) ^ (1 / 1000 : ℝ)) * (4 * A * B / (F : ℝ)) ≤
          8 * A * B / (F₀ : ℝ) ^ (999 / 1000 : ℝ) := by
        calc (2 * (F : ℝ) ^ (1 / 1000 : ℝ)) * (4 * A * B / (F : ℝ))
            = 8 * A * B * ((F : ℝ) ^ (1 / 1000 : ℝ) / (F : ℝ)) := by ring
          _ = 8 * A * B / (F : ℝ) ^ (999 / 1000 : ℝ) := by rw [hFrpow_div]; ring
          _ ≤ 8 * A * B / (F₀ : ℝ) ^ (999 / 1000 : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hF0pos _) h999_le
      have hterm2 : (2 * (F : ℝ) ^ (1 / 1000 : ℝ)) *
            (4 * (F : ℝ) * Real.sqrt (A * B) + 4 * A * Real.sqrt B + 4 * B * Real.sqrt A +
              4 * (F : ℝ) * Real.sqrt B + 4 * B) ≤
          8 * (M₀ : ℝ) ^ (1 / 1000 : ℝ) *
            ((M₀ : ℝ) * Real.sqrt (A * B) + A * Real.sqrt B + B * Real.sqrt A +
              (M₀ : ℝ) * Real.sqrt B + B) := by
        have hinner : 4 * (F : ℝ) * Real.sqrt (A * B) + 4 * A * Real.sqrt B + 4 * B * Real.sqrt A +
              4 * (F : ℝ) * Real.sqrt B + 4 * B ≤
            4 * ((M₀ : ℝ) * Real.sqrt (A * B) + A * Real.sqrt B + B * Real.sqrt A +
              (M₀ : ℝ) * Real.sqrt B + B) := by
          have : (F : ℝ) * Real.sqrt (A * B) ≤ (M₀ : ℝ) * Real.sqrt (A * B) := by gcongr
          have : (F : ℝ) * Real.sqrt B ≤ (M₀ : ℝ) * Real.sqrt B := by gcongr
          linarith
        calc (2 * (F : ℝ) ^ (1 / 1000 : ℝ)) *
              (4 * (F : ℝ) * Real.sqrt (A * B) + 4 * A * Real.sqrt B + 4 * B * Real.sqrt A +
                4 * (F : ℝ) * Real.sqrt B + 4 * B)
            ≤ (2 * (M₀ : ℝ) ^ (1 / 1000 : ℝ)) *
                (4 * ((M₀ : ℝ) * Real.sqrt (A * B) + A * Real.sqrt B + B * Real.sqrt A +
                  (M₀ : ℝ) * Real.sqrt B + B)) :=
              mul_le_mul (by linarith) hinner (by positivity) (by positivity)
          _ = 8 * (M₀ : ℝ) ^ (1 / 1000 : ℝ) *
                ((M₀ : ℝ) * Real.sqrt (A * B) + A * Real.sqrt B + B * Real.sqrt A +
                  (M₀ : ℝ) * Real.sqrt B + B) := by ring
      have hcomb := mul_le_mul_of_nonneg_left (hbd.trans hprod)
        (by positivity : 0 ≤ 2 * (F : ℝ) ^ (1 / 1000 : ℝ))
      refine hpull.trans (hcomb.trans ?_)
      linarith
    calc ∑ f ∈ Finset.Ioc F₀ M₀, (f : ℝ) ^ (1 / 1000 : ℝ) * (1 / (f : ℝ)) * G f
        ≤ ∑ f ∈ ((Finset.range (Nat.log 2 M₀ + 1)).filter (fun j => 2 ^ j * F₀ ≤ M₀)).biUnion
            (fun j => Finset.Ioc (2 ^ j * F₀) (2 * (2 ^ j * F₀))),
            (f : ℝ) ^ (1 / 1000 : ℝ) * (1 / (f : ℝ)) * G f :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun f _ _ =>
            mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hG_nn f))
      _ ≤ ∑ j ∈ (Finset.range (Nat.log 2 M₀ + 1)).filter (fun j => 2 ^ j * F₀ ≤ M₀),
            ∑ f ∈ Finset.Ioc (2 ^ j * F₀) (2 * (2 ^ j * F₀)),
              (f : ℝ) ^ (1 / 1000 : ℝ) * (1 / (f : ℝ)) * G f :=
          sum_biUnion_le_sum_real _ _ _ (fun f =>
            mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hG_nn f))
      _ ≤ ∑ _j ∈ (Finset.range (Nat.log 2 M₀ + 1)).filter (fun j => 2 ^ j * F₀ ≤ M₀), _ :=
          Finset.sum_le_sum hdyad
      _ ≤ ((Nat.log 2 M₀ + 1 : ℕ) : ℝ) * _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hfinal_sum : ∑ f ∈ Finset.Icc 2 M₀,
        (∑ m ∈ Finset.Icc 1 (M₀ / f),
          (((f * m).divisors.card : ℝ) ^ k) / (Nat.totient (f * m) : ℝ)) * G f ≤
      4 * C₀ * (1 + Real.log (M₀ : ℝ)) ^ (2 ^ k + 2) *
        ∑ f ∈ Finset.Icc 2 M₀, (f : ℝ) ^ (1 / 1000 : ℝ) * (1 / (f : ℝ)) * G f := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro f hf
    have h1 := mul_le_mul_of_nonneg_right (hcoeff f hf) (hG_nn f)
    linarith
  refine hstep1.trans (hfinal_sum.trans ?_)
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left (add_le_add hsmall hlarge) (by positivity)

/-! ### Part 2: Exact `d / φ(d)` Finite Expansion & Smooth Kloosterman AP Bound -/

/-- Exact finite expansion `(d : ℝ) / (d.totient : ℝ) = ∑ e ∈ d.divisors.filter Squarefree, 1 / φ(e)`
for every `d ≥ 1`. -/
lemma div_totient_eq_sum_sqfree_inv_totient (d : ℕ) (hd : 1 ≤ d) :
    (d : ℝ) / (Nat.totient d : ℝ) =
      ∑ e ∈ d.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient e : ℝ) := by
  have hd0 : d ≠ 0 := by omega
  have hphi_eq := ExceptionalModuli.totient_cast_eq_mul_prod_primeFactors hd0
  set P := d.primeFactors
  have hprod_ne : (∏ p ∈ P, (1 - 1 / (p : ℝ))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp_ne : (p : ℝ) ≠ 0 := by positivity
    intro h0
    have : (1 : ℝ) = 1 / (p : ℝ) := by linarith
    rw [eq_div_iff hp_ne] at this
    linarith
  have hdiv_prod : (d : ℝ) / (Nat.totient d : ℝ) =
      ∏ p ∈ P, ((1 : ℝ) / ((p : ℝ) - 1) + 1) := by
    rw [hphi_eq]
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
    have h1 : (d : ℝ) / ((d : ℝ) * ∏ p ∈ P, (1 - 1 / (p : ℝ))) =
        (∏ p ∈ P, (1 - 1 / (p : ℝ)))⁻¹ := by
      field_simp [hd_ne, hprod_ne]
    rw [h1, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp_ne : (p : ℝ) ≠ 0 := by linarith
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp_ne, hp1_ne]
    ring
  rw [hdiv_prod, Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one]
  refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
  · intro S hS
    have hsub : S ⊆ P := Finset.mem_powerset.mp hS
    have hpr : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    have hdvd : (∏ p ∈ S, p) ∣ d := by
      clear hS hphi_eq hprod_ne hdiv_prod
      induction S using Finset.induction with
      | empty => simp
      | insert p t hpt ih =>
        rw [Finset.prod_insert hpt]
        have hpP : p ∈ P := hsub (Finset.mem_insert_self p t)
        have hp_dvd : p ∣ d := (Nat.mem_primeFactors.mp hpP).2.1
        have ht_dvd : (∏ q ∈ t, q) ∣ d :=
          ih (fun q hq => hsub (Finset.mem_insert_of_mem hq))
             (fun q hq => hpr q (Finset.mem_insert_of_mem hq))
        have hcop : Nat.Coprime p (∏ q ∈ t, q) :=
          Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes (hpr p (Finset.mem_insert_self p t))
              (hpr q (Finset.mem_insert_of_mem hq))).mpr (fun h => hpt (h ▸ hq))
        exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd ht_dvd
    have hsq : Squarefree (∏ p ∈ S, p) := by
      clear hS hsub hdvd hphi_eq hprod_ne hdiv_prod
      induction S using Finset.induction with
      | empty => simp
      | insert p t hpt ih =>
        rw [Finset.prod_insert hpt, Nat.squarefree_mul_iff]
        have hp_pr := hpr p (Finset.mem_insert_self p t)
        have ht_pr : ∀ q ∈ t, q.Prime := fun q hq => hpr q (Finset.mem_insert_of_mem hq)
        refine ⟨Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes hp_pr (ht_pr q hq)).mpr (fun h => hpt (h ▸ hq)),
          hp_pr.squarefree, ih ht_pr⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hd0⟩, hsq⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have hsub₁ : S₁ ⊆ P := Finset.mem_powerset.mp hS₁
    have hsub₂ : S₂ ⊆ P := Finset.mem_powerset.mp hS₂
    have hpf : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∏ p ∈ T, p).primeFactors = T := by
      intro T hT
      induction T using Finset.induction with
      | empty => simp
      | insert p t hpt ih =>
        rw [Finset.prod_insert hpt]
        have hp_pr := hT p (Finset.mem_insert_self p t)
        have ht_pr : ∀ q ∈ t, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime p (∏ q ∈ t, q) :=
          Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes hp_pr (ht_pr q hq)).mpr (fun h => hpt (h ▸ hq))
        rw [hcop.primeFactors_mul, hp_pr.primeFactors, ih ht_pr]
        ext q; simp
    have h1 := hpf S₁ (fun p hp => Nat.prime_of_mem_primeFactors (hsub₁ hp))
    have h2 := hpf S₂ (fun p hp => Nat.prime_of_mem_primeFactors (hsub₂ hp))
    rw [← h1, ← h2, heq]
  · intro e he
    have hdvd : e ∣ d := (Nat.mem_divisors.mp (Finset.mem_filter.mp he).1).1
    have hsq : Squarefree e := (Finset.mem_filter.mp he).2
    refine ⟨e.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hd0),
      Nat.prod_primeFactors_of_squarefree hsq⟩
  · intro S hS
    have hsub : S ⊆ P := Finset.mem_powerset.mp hS
    have hpr : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    have htot : ((∏ p ∈ S, p).totient : ℝ) = ∏ p ∈ S, ((p : ℝ) - 1) := by
      clear hS hsub hphi_eq hprod_ne hdiv_prod
      induction S using Finset.induction with
      | empty => simp
      | insert p t hpt ih =>
        rw [Finset.prod_insert hpt, Finset.prod_insert hpt]
        have hp_pr := hpr p (Finset.mem_insert_self p t)
        have ht_pr : ∀ q ∈ t, q.Prime := fun q hq => hpr q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime p (∏ q ∈ t, q) :=
          Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes hp_pr (ht_pr q hq)).mpr (fun h => hpt (h ▸ hq))
        rw [Nat.totient_mul hcop, Nat.totient_prime hp_pr, Nat.cast_mul, ih ht_pr]
        congr 1
        rw [Nat.cast_sub hp_pr.one_lt.le, Nat.cast_one]
    rw [htot]
    simp only [one_div, Finset.prod_inv_distrib]

lemma integrable_finset_sum_eC {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i)) :
    MeasureTheory.Integrable (fun ξ => ∑ i ∈ s, f i ξ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have h1 : (fun ξ => ∑ i ∈ insert a t, f i ξ) =
        (fun ξ => f a ξ + ∑ i ∈ t, f i ξ) := by
      funext ξ; exact Finset.sum_insert hat
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma integral_finset_sum_eC {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i)) :
    (∫ ξ : ℝ, ∑ i ∈ s, f i ξ) = ∑ i ∈ s, ∫ ξ : ℝ, f i ξ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have h1 : (fun ξ => ∑ i ∈ insert a t, f i ξ) =
        (fun ξ => f a ξ + ∑ i ∈ t, f i ξ) := by
      funext ξ; exact Finset.sum_insert hat
    rw [h1, Finset.sum_insert hat]
    have hint_t : MeasureTheory.Integrable (fun ξ => ∑ i ∈ t, f i ξ) :=
      integrable_finset_sum_eC t f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a t)) hint_t,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Smooth `weightKernel`-weighted incomplete Kloosterman AP bound on any squarefree modulus `q`. -/
theorem smooth_weightKernel_kloosterman_ap_le :
    ∃ C_wk : ℝ, 0 < C_wk ∧
    ∀ (q L k : ℕ) [NeZero q], Squarefree q →
      ∀ (b A : ℤ) (α β k_u b_u : ℝ),
        L ≤ q / Nat.gcd k q →
        ‖∑ t ∈ (Finset.range L).filter
              (fun t : ℕ => IsUnit (((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q)),
            SwitchSqrt.weightKernel α β (k_u * (t : ℝ) + b_u) *
              SwitchSqrt.eC (((A : ℝ) *
                (((((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q)⁻¹).val : ℝ)) / (q : ℝ))‖ ≤
          C_wk * (1 + |α| + |β|) ^ 2 *
            ((Nat.divisors q).card : ℝ) *
            Real.sqrt ((Nat.gcd A.natAbs q : ℝ) * (q : ℝ)) *
            (2 * Real.log (q : ℝ) + 6) := by
  obtain ⟨C_F, hCF, hFsep⟩ := SwitchSqrt.weightKernel_fourier_separation
  refine ⟨C_F, hCF, ?_⟩
  intro q L k hq_nz hq_sq b A α β k_u b_u hL_le
  obtain ⟨hInt, hL1, _, hInv⟩ := hFsep α β
  set Tset := (Finset.range L).filter
    (fun t : ℕ => IsUnit (((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q))
  let kloos (t : ℕ) : ℂ :=
    SwitchSqrt.eC (((A : ℝ) *
      (((((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q)⁻¹).val : ℝ)) / (q : ℝ))
  have hint_t : ∀ t ∈ Tset,
      MeasureTheory.Integrable (fun ξ : ℝ =>
        (𝓕 (SwitchSqrt.weightKernel α β) ξ * SwitchSqrt.eC (ξ * (k_u * (t : ℝ) + b_u))) *
          kloos t) := by
    intro t _
    have hmeas : MeasureTheory.AEStronglyMeasurable
        (fun ξ : ℝ =>
          (𝓕 (SwitchSqrt.weightKernel α β) ξ * SwitchSqrt.eC (ξ * (k_u * (t : ℝ) + b_u))) *
            kloos t) MeasureTheory.volume := by
      have hc1 : Continuous (fun ξ : ℝ => SwitchSqrt.eC (ξ * (k_u * (t : ℝ) + b_u))) := by
        unfold SwitchSqrt.eC
        fun_prop
      exact ((hInt.aestronglyMeasurable.mul hc1.aestronglyMeasurable).mul
        MeasureTheory.aestronglyMeasurable_const)
    refine hInt.mono hmeas (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, norm_mul, SwitchSqrt.norm_eC, SwitchSqrt.norm_eC, mul_one, mul_one]
  have hswap :
      (∑ t ∈ Tset, SwitchSqrt.weightKernel α β (k_u * (t : ℝ) + b_u) * kloos t) =
      ∫ ξ : ℝ, (𝓕 (SwitchSqrt.weightKernel α β) ξ * SwitchSqrt.eC (ξ * b_u)) *
        ∑ t ∈ Tset, SwitchSqrt.eC ((ξ * k_u) * (t : ℝ)) * kloos t := by
    have h1 : (∑ t ∈ Tset, SwitchSqrt.weightKernel α β (k_u * (t : ℝ) + b_u) * kloos t) =
        ∑ t ∈ Tset, ∫ ξ : ℝ,
          (𝓕 (SwitchSqrt.weightKernel α β) ξ * SwitchSqrt.eC (ξ * (k_u * (t : ℝ) + b_u))) *
            kloos t := by
      apply Finset.sum_congr rfl
      intro t _
      rw [hInv (k_u * (t : ℝ) + b_u), ← MeasureTheory.integral_mul_const]
    rw [h1, ← integral_finset_sum_eC Tset _ hint_t]
    congr 1; funext ξ
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    have heq : ξ * (k_u * (t : ℝ) + b_u) = ξ * b_u + (ξ * k_u) * (t : ℝ) := by ring
    rw [heq, SwitchSqrt.eC_add]
    ring
  rw [hswap]
  set B_kl : ℝ := ((Nat.divisors q).card : ℝ) *
    Real.sqrt ((Nat.gcd A.natAbs q : ℝ) * (q : ℝ)) * (2 * Real.log (q : ℝ) + 6)
  have hB_nn : 0 ≤ B_kl := by
    dsimp [B_kl]
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have _hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
    positivity
  calc ‖∫ ξ : ℝ, (𝓕 (SwitchSqrt.weightKernel α β) ξ * SwitchSqrt.eC (ξ * b_u)) *
          ∑ t ∈ Tset, SwitchSqrt.eC ((ξ * k_u) * (t : ℝ)) * kloos t‖
      ≤ ∫ ξ : ℝ, ‖(𝓕 (SwitchSqrt.weightKernel α β) ξ * SwitchSqrt.eC (ξ * b_u)) *
          ∑ t ∈ Tset, SwitchSqrt.eC ((ξ * k_u) * (t : ℝ)) * kloos t‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : ℝ, ‖𝓕 (SwitchSqrt.weightKernel α β) ξ‖ * B_kl := by
        refine MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hInt.norm.mul_const B_kl)
          (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [norm_mul, norm_mul, SwitchSqrt.norm_eC, mul_one]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact incomplete_kloosterman_ap_squarefree_le q L k hq_sq b A (ξ * k_u) hL_le
    _ = (∫ ξ : ℝ, ‖𝓕 (SwitchSqrt.weightKernel α β) ξ‖) * B_kl :=
        MeasureTheory.integral_mul_const _ _
    _ ≤ (C_F * (1 + |α| + |β|) ^ 2) * B_kl :=
        mul_le_mul_of_nonneg_right hL1 hB_nn
    _ = C_F * (1 + |α| + |β|) ^ 2 *
          ((Nat.divisors q).card : ℝ) *
          Real.sqrt ((Nat.gcd A.natAbs q : ℝ) * (q : ℝ)) *
          (2 * Real.log (q : ℝ) + 6) := by
        dsimp [B_kl]; ring

/-! ### Part 3: Periodic Poisson Truncation Valid for All `M : ℕ` (Including `M = 0`) -/

private lemma tsum_int_tail_pow_le (M : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (g : ℤ → ℝ) (hg_nn : ∀ h, 0 ≤ g h) (hg_sum : Summable g)
    (hg_bd : ∀ h : ℤ, h ≠ 0 → g h ≤ K * (1 / (h.natAbs : ℝ) ^ 2)) :
    (∑' h : {x : ℤ // x ∉ Finset.Icc (-(M : ℤ)) (M : ℤ)}, g h) ≤
      2 * K * (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) := by
  let S : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hiff : ∀ h : ℤ, h ∉ S ↔ M < h.natAbs := by
    intro h; simp only [S, Finset.mem_Icc]; omega
  have hsub_eq : (∑' h : {x : ℤ // x ∉ S}, g h) =
      ∑' h : ℤ, if M < h.natAbs then g h else 0 := by
    have h1 : (∑' h : ({x : ℤ | x ∉ S} : Set ℤ), g h) =
        ∑' h : ℤ, ({x : ℤ | x ∉ S} : Set ℤ).indicator g h :=
      tsum_subtype {x : ℤ | x ∉ S} g
    refine h1.trans ?_
    congr 1; ext h
    simp only [Set.indicator, Set.mem_ofPred_eq, hiff]
  rw [hsub_eq]
  let f : ℤ → ℝ := fun h => if M < h.natAbs then g h else 0
  have hsum_ind : Summable f :=
    Summable.of_nonneg_of_le
      (fun h => by dsimp only [f]; by_cases hlt : M < h.natAbs <;> simp [hlt, hg_nn h])
      (fun h => by dsimp only [f]; by_cases hlt : M < h.natAbs <;> simp [hlt, hg_nn h]) hg_sum
  have hpos_f : Summable (fun n : ℕ => f (n : ℤ)) :=
    (summable_int_iff_summable_nat_and_neg.mp hsum_ind).1
  have hneg_f0 : Summable (fun n : ℕ => f (-(n : ℤ))) :=
    (summable_int_iff_summable_nat_and_neg.mp hsum_ind).2
  have hneg_f : Summable (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) :=
    (summable_nat_add_iff 1).mpr hneg_f0
  have hint_nat : (∑' h : ℤ, f h) =
      (∑' n : ℕ, if M < n then g (n : ℤ) else 0) +
      (∑' n : ℕ, if M < n + 1 then g (-((n + 1 : ℕ) : ℤ)) else 0) := by
    rw [tsum_of_nat_of_neg_add_one (f := f) hpos_f hneg_f]
    have h1 : (fun n : ℕ => f (n : ℤ)) = (fun n : ℕ => if M < n then g (n : ℤ) else 0) := by
      ext n; simp only [f, Int.natAbs_natCast]
    have h2 : (fun n : ℕ => f (-((n : ℤ) + 1))) =
        (fun n : ℕ => if M < n + 1 then g (-((n + 1 : ℕ) : ℤ)) else 0) := by
      ext n
      have heq : -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [heq]; simp only [f, Int.natAbs_neg, Int.natAbs_natCast]
    rw [h1, h2]
  change (∑' h : ℤ, f h) ≤ _
  rw [hint_nat]
  have hpos_s : Summable (fun n : ℕ => if M < n then g (n : ℤ) else 0) := by
    simpa [f] using hpos_f
  have hneg_s0 : Summable (fun n : ℕ => if M < n then g (-(n : ℤ)) else 0) := by
    simpa [f] using hneg_f0
  have hζ : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsm_r : Summable (fun n : ℕ => K * ((1 : ℝ) / (n : ℝ) ^ 2)) := hζ.mul_left K
  have hpos_bd : (∑' n : ℕ, if M < n then g (n : ℤ) else 0) ≤
      K * (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) := by
    have hle : ∀ n : ℕ, (if M < n then g (n : ℤ) else 0) ≤
        K * ((1 : ℝ) / (n : ℝ) ^ 2) := by
      intro n
      by_cases hMn : M < n
      · simp only [hMn, ↓reduceIte]; simpa using hg_bd (n : ℤ) (by omega)
      · simp only [hMn, ↓reduceIte]; positivity
    calc (∑' n : ℕ, if M < n then g (n : ℤ) else 0)
        ≤ ∑' n : ℕ, K * ((1 : ℝ) / (n : ℝ) ^ 2) := Summable.tsum_le_tsum hle hpos_s hsm_r
      _ = K * (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) := tsum_mul_left
  have hneg_bd : (∑' n : ℕ, if M < n + 1 then g (-((n + 1 : ℕ) : ℤ)) else 0) ≤
      K * (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) := by
    have h0 : (if M < 0 then g (-((0 : ℕ) : ℤ)) else 0) = 0 := by simp
    have hshift : (∑' n : ℕ, if M < n + 1 then g (-((n + 1 : ℕ) : ℤ)) else 0) =
        ∑' k : ℕ, if M < k then g (-(k : ℤ)) else 0 := by
      rw [hneg_s0.tsum_eq_zero_add, h0, zero_add]
    rw [hshift]
    have hle : ∀ k : ℕ, (if M < k then g (-(k : ℤ)) else 0) ≤
        K * ((1 : ℝ) / (k : ℝ) ^ 2) := by
      intro k
      by_cases hMk : M < k
      · simp only [hMk, ↓reduceIte]; simpa using hg_bd (-(k : ℤ)) (by omega)
      · simp only [hMk, ↓reduceIte]; positivity
    calc (∑' k : ℕ, if M < k then g (-(k : ℤ)) else 0)
        ≤ ∑' k : ℕ, K * ((1 : ℝ) / (k : ℝ) ^ 2) := Summable.tsum_le_tsum hle hneg_s0 hsm_r
      _ = K * (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) := tsum_mul_left
  linarith

/-- Truncated Poisson summation for `bumpC` along an AP valid for ALL `M : ℕ` (including `M = 0`)
and any decay order `P : ℕ`. -/
theorem poisson_ap_bump_trunc_any (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (a : ℤ) (R₀ L : ℝ), 0 < L → ∀ (M : ℕ),
      ‖(∑' m : ℤ, SwitchSqrt.bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / L)) -
        ((L / (d : ℝ) : ℝ) : ℂ) *
          ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
              SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖ ≤
        C * ((d : ℝ) / L) * ((d : ℝ) / (((M + 1 : ℕ) : ℝ) * L)) ^ P := by
  obtain ⟨C_dec, hC_dec, hdec⟩ := SwitchSqrt.bumpHat_decay (P + 2)
  have hζ : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  set Z2 : ℝ := ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2
  have hZ2_pos : 0 < Z2 := by
    have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 ≤ Z2 :=
      Summable.le_tsum hζ 1 (fun _ _ => by positivity)
    norm_num at h1; linarith
  refine ⟨2 * C_dec * Z2, by positivity, ?_⟩
  intro d hd a R₀ L hL M
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hM1pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  rw [SwitchSqrt.poisson_ap_bump d hd a R₀ L hL]
  let f (h : ℤ) : ℂ :=
    SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
      SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))
  have hf_bd2 : ∀ h : ℤ, h ≠ 0 →
      ‖f h‖ ≤ C_dec * ((d : ℝ) / L) ^ (P + 2) * (1 / (h.natAbs : ℝ) ^ (P + 2)) := by
    intro h hh
    dsimp only [f]
    rw [norm_mul, SwitchSqrt.norm_eC, mul_one]
    have h1 := hdec ((h : ℝ) * L / (d : ℝ))
    have habs : |(h : ℝ) * L / (d : ℝ)| = (h.natAbs : ℝ) * (L / (d : ℝ)) := by
      rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos hdpos, ← Int.cast_abs, Int.abs_eq_natAbs,
        Int.cast_natCast]
      ring
    have hpos_h : (0 : ℝ) < (h.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hh
    have hden_le : ((h.natAbs : ℝ) * (L / (d : ℝ))) ^ (P + 2) ≤
        (1 + |(h : ℝ) * L / (d : ℝ)|) ^ (P + 2) := by
      rw [habs]
      exact pow_le_pow_left₀ (by positivity) (by linarith) (P + 2)
    calc ‖SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ))‖
        ≤ C_dec / (1 + |(h : ℝ) * L / (d : ℝ)|) ^ (P + 2) := h1
      _ ≤ C_dec / ((h.natAbs : ℝ) * (L / (d : ℝ))) ^ (P + 2) :=
          div_le_div_of_nonneg_left hC_dec.le (by positivity) hden_le
      _ = C_dec * ((d : ℝ) / L) ^ (P + 2) * (1 / (h.natAbs : ℝ) ^ (P + 2)) := by
          rw [mul_pow, div_pow, div_pow]
          field_simp [hpos_h.ne', hL.ne', hdpos.ne']
  have hf_sum : Summable (fun h : ℤ => ‖f h‖) := by
    have h1lt : 1 < P + 2 := by omega
    have hnat : Summable (fun n : ℕ => C_dec * ((d : ℝ) / L) ^ (P + 2) * (1 / (n : ℝ) ^ (P + 2))) :=
      (Real.summable_one_div_nat_pow.mpr h1lt).mul_left _
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine Summable.of_norm_bounded_eventually_nat
        (g := fun n : ℕ => C_dec * ((d : ℝ) / L) ^ (P + 2) * (1 / (n : ℝ) ^ (P + 2))) hnat ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      simpa using hf_bd2 (n : ℤ) (by omega)
    · refine Summable.of_norm_bounded_eventually_nat
        (g := fun n : ℕ => C_dec * ((d : ℝ) / L) ^ (P + 2) * (1 / (n : ℝ) ^ (P + 2))) hnat ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      simpa using hf_bd2 (-(n : ℤ)) (by omega)
  have hf_summable : Summable f := hf_sum.of_norm
  let S : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hsplit := hf_summable.sum_add_tsum_compl (s := S)
  have hsub : (∑' h : ℤ, f h) - ∑ h ∈ S, f h = ∑' h : {x : ℤ // x ∉ S}, f h := by
    linear_combination -hsplit
  rw [← mul_sub, hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  let g_out (h : ℤ) : ℝ := if h ∈ S then 0 else ‖f h‖
  have hg_sum : Summable g_out :=
    hf_sum.of_nonneg_of_le (fun h => by dsimp [g_out]; split_ifs <;> positivity)
      (fun h => by dsimp [g_out]; split_ifs <;> simp [norm_nonneg])
  have hsub_g : (∑' h : {x : ℤ // x ∉ S}, ‖f h‖) = ∑' h : {x : ℤ // x ∉ S}, g_out h := by
    congr 1; ext ⟨h, hh⟩; simp [g_out, hh]
  set K_fac : ℝ := C_dec * ((d : ℝ) / L) ^ (P + 2) / ((M + 1 : ℕ) : ℝ) ^ P
  have hg_bd : ∀ h : ℤ, h ≠ 0 → g_out h ≤ K_fac * (1 / (h.natAbs : ℝ) ^ 2) := by
    intro h hh
    dsimp [g_out]
    by_cases hmem : h ∈ S
    · simp only [hmem, ↓reduceIte]; dsimp [K_fac]; positivity
    · simp only [hmem, ↓reduceIte]
      have hge_M1 : M + 1 ≤ h.natAbs := by simp only [S, Finset.mem_Icc] at hmem; omega
      have hge_M1_R : ((M + 1 : ℕ) : ℝ) ≤ (h.natAbs : ℝ) := by exact_mod_cast hge_M1
      calc ‖f h‖
          ≤ C_dec * ((d : ℝ) / L) ^ (P + 2) * (1 / (h.natAbs : ℝ) ^ (P + 2)) := hf_bd2 h hh
        _ = C_dec * ((d : ℝ) / L) ^ (P + 2) /
              ((h.natAbs : ℝ) ^ P * (h.natAbs : ℝ) ^ 2) := by
            rw [pow_add]; ring
        _ ≤ C_dec * ((d : ℝ) / L) ^ (P + 2) /
              (((M + 1 : ℕ) : ℝ) ^ P * (h.natAbs : ℝ) ^ 2) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) hge_M1_R P) (by positivity)
        _ = K_fac * (1 / (h.natAbs : ℝ) ^ 2) := by dsimp [K_fac]; ring
  have htail_norm : ‖∑' h : {x : ℤ // x ∉ S}, f h‖ ≤ 2 * K_fac * Z2 :=
    (norm_tsum_le_tsum_norm (hf_sum.subtype (· ∉ S))).trans
      (hsub_g.le.trans (tsum_int_tail_pow_le M K_fac (by dsimp [K_fac]; positivity) g_out
        (fun h => by dsimp [g_out]; split_ifs <;> positivity) hg_sum hg_bd))
  calc (L / (d : ℝ)) * ‖∑' h : {x : ℤ // x ∉ S}, f h‖
      ≤ (L / (d : ℝ)) * (2 * K_fac * Z2) :=
        mul_le_mul_of_nonneg_left htail_norm (by positivity)
    _ = 2 * C_dec * Z2 * ((d : ℝ) / L) * ((d : ℝ) / (((M + 1 : ℕ) : ℝ) * L)) ^ P := by
        dsimp [K_fac]
        have hpowP2 : ((d : ℝ) / L) ^ (P + 2) =
            ((d : ℝ) / L) * ((d : ℝ) / L) * ((d : ℝ) / L) ^ P := by
          rw [pow_add, pow_two]; ring
        have hdivP : ((d : ℝ) / (((M + 1 : ℕ) : ℝ) * L)) ^ P =
            ((d : ℝ) / L) ^ P / ((M + 1 : ℕ) : ℝ) ^ P := by
          rw [div_pow, div_pow, mul_pow]
          field_simp [hL.ne', hM1pos.ne']
        rw [hpowP2, hdivP]
        field_simp [hdpos.ne', hL.ne', hM1pos.ne']

/-- Periodic truncated Poisson summation on `Finset.Icc 1 N_top` for any function `ψ : ℕ → ℝ`
evaluated at `m % d`, valid for ALL `M : ℕ` (including `M = 0`). -/
theorem periodic_bump_poisson_trunc
    {P : ℕ} {C_P : ℝ}
    (hPois : ∀ (d : ℕ), 1 ≤ d → ∀ (a : ℤ) (R₀ L : ℝ), 0 < L → ∀ (M : ℕ),
      ‖(∑' m : ℤ, SwitchSqrt.bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / L)) -
        ((L / (d : ℝ) : ℝ) : ℂ) *
          ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
              SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖ ≤
        C_P * ((d : ℝ) / L) * ((d : ℝ) / (((M + 1 : ℕ) : ℝ) * L)) ^ P)
    {d N_top M : ℕ} {R₀ L : ℝ} (ψ : ℕ → ℝ)
    (hd : 1 ≤ d) (hR₀ : 0 ≤ R₀) (hL : 0 < L) (hN : R₀ + 3 * L ≤ (N_top : ℝ)) :
    let Hset := (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun h : ℤ => h ≠ 0)
    ‖((∑ m ∈ Finset.Icc 1 N_top,
        SwitchSqrt.bumpFun (((m : ℝ) - R₀) / L) * ψ (m % d) : ℝ) : ℂ) -
      (((L / (d : ℝ)) * (SwitchSqrt.bumpHat 0).re *
        ∑ a ∈ Finset.range d, ψ a : ℝ) : ℂ) -
      ((L / (d : ℝ) : ℝ) : ℂ) *
        ∑ h ∈ Hset,
          SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
            SwitchSqrt.eC (-(h : ℝ) * R₀ / (d : ℝ)) *
            ∑ a ∈ Finset.range d,
              ((ψ a : ℝ) : ℂ) * SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (d : ℝ))‖ ≤
      C_P * (∑ a ∈ Finset.range d, |ψ a|) *
        ((d : ℝ) / L) * ((d : ℝ) / (((M + 1 : ℕ) : ℝ) * L)) ^ P := by
  intro Hset
  obtain ⟨c₀, _, _, hc₀_eq⟩ := SwitchSqrt.bumpHat_zero_real
  have hc₀_re : (SwitchSqrt.bumpHat 0).re = c₀ := by rw [hc₀_eq]; simp
  have hpart : (∑ m ∈ Finset.Icc 1 N_top,
        SwitchSqrt.bumpFun (((m : ℝ) - R₀) / L) * ψ (m % d)) =
      ∑ a ∈ Finset.range d, ψ a *
        ∑ m ∈ (Finset.Icc 1 N_top).filter (fun m => m % d = a),
          SwitchSqrt.bumpFun (((m : ℝ) - R₀) / L) := by
    have hmaps : ∀ m ∈ Finset.Icc 1 N_top, m % d ∈ Finset.range d :=
      fun m _ => Finset.mem_range.mpr (Nat.mod_lt m (by omega))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [(Finset.mem_filter.mp hm).2, mul_comm]
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by simp
  have hIcc_split : ∀ g : ℤ → ℂ,
      ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g h = g 0 + ∑ h ∈ Hset, g h := by
    intro g
    rw [← Finset.add_sum_erase _ _ h0_mem]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext h; simp [Hset, and_comm]
  have hrewrite :
      ((∑ m ∈ Finset.Icc 1 N_top,
          SwitchSqrt.bumpFun (((m : ℝ) - R₀) / L) * ψ (m % d) : ℝ) : ℂ) -
        (((L / (d : ℝ)) * (SwitchSqrt.bumpHat 0).re *
          ∑ a ∈ Finset.range d, ψ a : ℝ) : ℂ) -
        ((L / (d : ℝ) : ℝ) : ℂ) *
          ∑ h ∈ Hset,
            SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
              SwitchSqrt.eC (-(h : ℝ) * R₀ / (d : ℝ)) *
              ∑ a ∈ Finset.range d,
                ((ψ a : ℝ) : ℂ) * SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (d : ℝ)) =
      ∑ a ∈ Finset.range d, ((ψ a : ℝ) : ℂ) *
        ((∑' m : ℤ, SwitchSqrt.bumpC ((((a : ℤ) : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / L)) -
          ((L / (d : ℝ) : ℝ) : ℂ) *
            ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
                SwitchSqrt.eC (((h : ℝ) * (((a : ℤ) : ℝ) - R₀)) / (d : ℝ))) := by
    rw [hpart, hc₀_re]
    have hsum_a : ∀ a ∈ Finset.range d,
        ((∑ m ∈ (Finset.Icc 1 N_top).filter (fun m => m % d = a),
            SwitchSqrt.bumpFun (((m : ℝ) - R₀) / L) : ℝ) : ℂ) =
          ∑' m : ℤ, SwitchSqrt.bumpC ((((a : ℤ) : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / L) := by
      intro a ha
      have hlt : a < d := Finset.mem_range.mp ha
      have h1 := SwitchSqrt.finset_ap_bump_eq_tsum d a N_top hd hlt R₀ L hR₀ hL hN
      simpa [SwitchSqrt.bumpC, Complex.ofReal_sum, Int.cast_natCast] using h1
    have hterm_split : ∀ a ∈ Finset.range d,
        ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
              SwitchSqrt.eC (((h : ℝ) * (((a : ℤ) : ℝ) - R₀)) / (d : ℝ)) =
          (c₀ : ℂ) + ∑ h ∈ Hset,
            SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
              SwitchSqrt.eC (-(h : ℝ) * R₀ / (d : ℝ)) *
              SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (d : ℝ)) := by
      intro a _
      rw [hIcc_split (fun h : ℤ =>
        SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
          SwitchSqrt.eC (((h : ℝ) * (((a : ℤ) : ℝ) - R₀)) / (d : ℝ)))]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [Int.cast_zero, zero_mul, zero_div, zero_mul, zero_div, hc₀_eq, SwitchSqrt.eC_zero, mul_one]
      · apply Finset.sum_congr rfl
        intro h _
        have hph : ((h : ℝ) * (((a : ℤ) : ℝ) - R₀)) / (d : ℝ) =
            (-(h : ℝ) * R₀ / (d : ℝ)) + (((h : ℝ) * (a : ℝ)) / (d : ℝ)) := by
          push_cast; ring
        rw [hph, SwitchSqrt.eC_add]
        ring
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    conv_rhs => enter [2, a]; rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    have hlhs1 : ∑ a ∈ Finset.range d, ((ψ a : ℝ) : ℂ) *
          ∑ m ∈ (Finset.Icc 1 N_top).filter (fun m => m % d = a),
            ((SwitchSqrt.bumpFun (((m : ℝ) - R₀) / L) : ℝ) : ℂ) =
        ∑ a ∈ Finset.range d, ((ψ a : ℝ) : ℂ) *
          (∑' m : ℤ, SwitchSqrt.bumpC ((((a : ℤ) : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / L)) := by
      apply Finset.sum_congr rfl
      intro a ha
      congr 1
      exact_mod_cast hsum_a a ha
    rw [hlhs1]
    have hrhs1 : ∑ a ∈ Finset.range d, ((ψ a : ℝ) : ℂ) *
          (((L / (d : ℝ) : ℝ) : ℂ) *
            ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
                SwitchSqrt.eC (((h : ℝ) * (((a : ℤ) : ℝ) - R₀)) / (d : ℝ))) =
        ((L / (d : ℝ) : ℝ) : ℂ) * (c₀ : ℂ) * (∑ a ∈ Finset.range d, ((ψ a : ℝ) : ℂ)) +
          ((L / (d : ℝ) : ℝ) : ℂ) * ∑ h ∈ Hset,
            SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
              SwitchSqrt.eC (-(h : ℝ) * R₀ / (d : ℝ)) *
              ∑ a ∈ Finset.range d,
                ((ψ a : ℝ) : ℂ) * SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (d : ℝ)) := by
      have hcongr : ∑ a ∈ Finset.range d, ((ψ a : ℝ) : ℂ) *
            (((L / (d : ℝ) : ℝ) : ℂ) *
              ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
                  SwitchSqrt.eC (((h : ℝ) * (((a : ℤ) : ℝ) - R₀)) / (d : ℝ))) =
          ∑ a ∈ Finset.range d,
            (((L / (d : ℝ) : ℝ) : ℂ) * (c₀ : ℂ) * ((ψ a : ℝ) : ℂ) +
              ((L / (d : ℝ) : ℝ) : ℂ) * ∑ h ∈ Hset,
                SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
                  SwitchSqrt.eC (-(h : ℝ) * R₀ / (d : ℝ)) *
                  (((ψ a : ℝ) : ℂ) * SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (d : ℝ)))) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [hterm_split a ha]
        rw [mul_add, mul_add]
        refine congrArg₂ (· + ·) ?_ ?_
        · ring
        · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro h _
          ring
      rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      refine congrArg₂ (· + ·) (by ring) (congrArg₂ (· * ·) rfl ?_)
      apply Finset.sum_congr rfl
      intro h _
      rw [← Finset.mul_sum]
    rw [hrhs1]
    ring
  rw [hrewrite]
  calc ‖∑ a ∈ Finset.range d, ((ψ a : ℝ) : ℂ) *
          ((∑' m : ℤ, SwitchSqrt.bumpC ((((a : ℤ) : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / L)) -
            ((L / (d : ℝ) : ℝ) : ℂ) *
              ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
                  SwitchSqrt.eC (((h : ℝ) * (((a : ℤ) : ℝ) - R₀)) / (d : ℝ)))‖
      ≤ ∑ a ∈ Finset.range d, |ψ a| *
          (C_P * ((d : ℝ) / L) * ((d : ℝ) / (((M + 1 : ℕ) : ℝ) * L)) ^ P) := by
        refine (norm_sum_le _ _).trans ?_
        apply Finset.sum_le_sum
        intro a _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hPois d hd (a : ℤ) R₀ L hL M) (abs_nonneg _)
    _ = C_P * (∑ a ∈ Finset.range d, |ψ a|) *
          ((d : ℝ) / L) * ((d : ℝ) / (((M + 1 : ℕ) : ℝ) * L)) ^ P := by
        rw [← Finset.sum_mul]; ring

/-! ### Part 4: `rowErr`, `apVar`, CS #1 Reduction, and Exact `h = 0` Variance Identity -/

/-- Row discrepancy of `Ip` modulo `d` against `m`:
`#{r ∈ Ip : (m * r) % d = N % d} - (if Coprime m d then |Ip| / φ(d) else 0)`. -/
noncomputable def rowErr (Ip : Finset ℕ) (N d m : ℕ) : ℝ :=
  (((Ip.filter (fun r => ((m * r) % d) = (N % d))).card : ℝ) -
    if Nat.Coprime m d then (Ip.card : ℝ) / (Nat.totient d : ℝ) else 0)

/-- Variance of `Ip` across reduced residue classes modulo `m`. -/
noncomputable def apVar (Ip : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ a ∈ (Finset.range m).filter (fun a => Nat.Coprime a m),
    (((Ip.filter (fun r => (r % m) = a)).card : ℝ) -
      (Ip.card : ℝ) / (Nat.totient m : ℝ)) ^ 2

lemma abs_rowErr_le (Ip : Finset ℕ) (N d m : ℕ) (hd : 1 ≤ d) :
    |rowErr Ip N d m| ≤ (Ip.card : ℝ) := by
  unfold rowErr
  have h1 : 0 ≤ ((Ip.filter (fun r => ((m * r) % d) = (N % d))).card : ℝ) :=
    Nat.cast_nonneg _
  have h2 : ((Ip.filter (fun r => ((m * r) % d) = (N % d))).card : ℝ) ≤ (Ip.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le _ _
  have hphi1 : (1 : ℝ) ≤ (Nat.totient d : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hd
  have h3 : 0 ≤ (if Nat.Coprime m d then (Ip.card : ℝ) / (Nat.totient d : ℝ) else 0) := by
    split_ifs <;> positivity
  have h4 : (if Nat.Coprime m d then (Ip.card : ℝ) / (Nat.totient d : ℝ) else 0) ≤
      (Ip.card : ℝ) := by
    split_ifs with hc
    · exact div_le_self (Nat.cast_nonneg _) hphi1
    · positivity
  rw [abs_le]
  constructor <;> linarith

/-- Decomposition of `discN (primeRect I J) N d` into `∑ q ∈ Jp, rowErr Ip N d q`
when every `r ∈ Ip` and `q ∈ Jp` is coprime to `d`. -/
lemma discN_primeRect_eq_sum_rowErr (I J : Finset ℕ) (N d : ℕ)
    (hI_cop : ∀ r ∈ I.filter Nat.Prime, Nat.Coprime r d)
    (hJ_cop : ∀ q ∈ J.filter Nat.Prime, Nat.Coprime q d) :
    discN (SwitchSqrt.primeRect I J) N d =
      ∑ q ∈ J.filter Nat.Prime, rowErr (I.filter Nat.Prime) N d q := by
  let Ip := I.filter Nat.Prime
  let Jp := J.filter Nat.Prime
  unfold discN rowErr
  have hpr_eq : SwitchSqrt.primeRect I J = Ip ×ˢ Jp := rfl
  rw [hpr_eq]
  have hcop_all : (Ip ×ˢ Jp).filter (fun v => Nat.Coprime (v.1 * v.2) d) = Ip ×ˢ Jp := by
    apply Finset.filter_true_of_mem
    intro v hv
    have hv1 := (Finset.mem_product.mp hv).1
    have hv2 := (Finset.mem_product.mp hv).2
    exact (hI_cop v.1 hv1).mul_left (hJ_cop v.2 hv2)
  rw [hcop_all, Finset.card_product, Nat.cast_mul]
  rw [Finset.sum_sub_distrib]
  have hmain : ∑ q ∈ Jp, (if Nat.Coprime q d then (Ip.card : ℝ) / (Nat.totient d : ℝ) else 0) =
      ((Ip.card : ℝ) * (Jp.card : ℝ)) / (Nat.totient d : ℝ) := by
    have hcongr : ∑ q ∈ Jp, (if Nat.Coprime q d then (Ip.card : ℝ) / (Nat.totient d : ℝ) else 0) =
        ∑ _q ∈ Jp, (Ip.card : ℝ) / (Nat.totient d : ℝ) := by
      apply Finset.sum_congr rfl
      intro q hq; simp [hJ_cop q hq]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    ring
  change (((((Ip ×ˢ Jp).filter (fun v => (v.1 * v.2) % d = N % d)).card : ℝ) -
      ((Ip.card : ℝ) * (Jp.card : ℝ)) / (Nat.totient d : ℝ)) =
    (∑ x ∈ Jp, (((Ip.filter (fun r => (x * r) % d = N % d)).card : ℝ))) -
      ∑ q ∈ Jp, (if Nat.Coprime q d then (Ip.card : ℝ) / (Nat.totient d : ℝ) else 0))
  rw [hmain]
  congr 1
  have hnat : ∀ (A B : Finset ℕ),
      ((A ×ˢ B).filter (fun v => (v.1 * v.2) % d = N % d)).card =
        ∑ q ∈ B, (A.filter (fun r => (q * r) % d = N % d)).card := by
    intro A B
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    simp [mul_comm]
  exact_mod_cast hnat Ip Jp

/-- Cauchy-Schwarz #1 and smooth bump majorization over `(d₁, q)` for Range-2 dyadic blocks. -/
theorem two_factor_cs1_reduction
    (N R₁ R₂ Q₁ Q₂ D₁ : ℕ) (S₂ : Finset ℕ) (α β : ℕ → ℝ) (M_α : ℝ)
    (hD₁ : 1 ≤ D₁) (_hR : R₁ < R₂) (hQ : Q₁ < Q₂)
    (hLQ_small : 2 * (Q₂ - Q₁) ≤ Q₁)
    (hMα_nn : 0 ≤ M_α)
    (hα_bd : ∀ d₁ ∈ Finset.Icc D₁ (2 * D₁), |α d₁| ≤ M_α)
    (hI_cop : ∀ d₁ ∈ Finset.Icc D₁ (2 * D₁), ∀ d₂ ∈ S₂,
      ∀ r ∈ (Finset.Ioc R₁ R₂).filter Nat.Prime, Nat.Coprime r (d₁ * d₂))
    (hJ_cop : ∀ d₁ ∈ Finset.Icc D₁ (2 * D₁), ∀ d₂ ∈ S₂,
      ∀ q ∈ (Finset.Ioc Q₁ Q₂).filter Nat.Prime, Nat.Coprime q (d₁ * d₂)) :
    let Ip := (Finset.Ioc R₁ R₂).filter Nat.Prime
    let L_Q := Q₂ - Q₁
    let Q₀ : ℝ := (Q₁ : ℝ) - (L_Q : ℝ)
    let S₁_dyad := (Finset.Icc D₁ (2 * D₁)).filter
      (fun d₁ => Odd d₁ ∧ Squarefree d₁ ∧ Nat.Coprime d₁ N)
    let D₁_supp := (Finset.Icc 1 (3 * D₁)).filter (fun d₁ => Odd d₁ ∧ Nat.Coprime d₁ N)
    (∑ d₁ ∈ S₁_dyad,
        |α d₁ * ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁),
          β d₂ * discN (SwitchSqrt.primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) N (d₁ * d₂)|) ^ 2 ≤
      M_α ^ 2 * (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
        ∑ d₁ ∈ D₁_supp, SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
          ∑ m ∈ Finset.Icc 1 (2 * Q₂), SwitchSqrt.bumpFun (((m : ℝ) - Q₀) / (L_Q : ℝ)) *
            (∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), β d₂ * rowErr Ip N (d₁ * d₂) m) ^ 2 := by
  intro Ip L_Q Q₀ S₁_dyad D₁_supp
  let Jp := (Finset.Ioc Q₁ Q₂).filter Nat.Prime
  let F (d₁ m : ℕ) : ℝ := ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), β d₂ * rowErr Ip N (d₁ * d₂) m
  have hstep_rewrite : ∀ d₁ ∈ S₁_dyad,
      (∑ d₂ ∈ S₂.filter (Nat.Coprime d₁),
        β d₂ * discN (SwitchSqrt.primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) N (d₁ * d₂)) =
        ∑ q ∈ Jp, F d₁ q := by
    intro d₁ hd₁
    have hd₁_Icc : d₁ ∈ Finset.Icc D₁ (2 * D₁) := (Finset.mem_filter.mp hd₁).1
    dsimp [F]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d₂ hd₂
    have hd₂_S : d₂ ∈ S₂ := (Finset.mem_filter.mp hd₂).1
    rw [discN_primeRect_eq_sum_rowErr _ _ N (d₁ * d₂)
      (hI_cop d₁ hd₁_Icc d₂ hd₂_S) (hJ_cop d₁ hd₁_Icc d₂ hd₂_S), Finset.mul_sum]
  have hpull_α :
      (∑ d₁ ∈ S₁_dyad,
        |α d₁ * ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁),
          β d₂ * discN (SwitchSqrt.primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) N (d₁ * d₂)|) ≤
      M_α * ∑ v ∈ S₁_dyad ×ˢ Jp, |F v.1 v.2| := by
    calc (∑ d₁ ∈ S₁_dyad,
            |α d₁ * ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁),
              β d₂ * discN (SwitchSqrt.primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) N (d₁ * d₂)|)
        = ∑ d₁ ∈ S₁_dyad, |α d₁| * |∑ q ∈ Jp, F d₁ q| := by
            apply Finset.sum_congr rfl
            intro d₁ hd₁
            rw [abs_mul, hstep_rewrite d₁ hd₁]
      _ ≤ ∑ d₁ ∈ S₁_dyad, M_α * ∑ q ∈ Jp, |F d₁ q| := by
            apply Finset.sum_le_sum
            intro d₁ hd₁
            exact mul_le_mul (hα_bd d₁ (Finset.mem_filter.mp hd₁).1)
              (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) hMα_nn
      _ = M_α * ∑ v ∈ S₁_dyad ×ˢ Jp, |F v.1 v.2| := by
            rw [← Finset.mul_sum, Finset.sum_product]
  have hcs : (∑ v ∈ S₁_dyad ×ˢ Jp, |F v.1 v.2|) ^ 2 ≤
      ((S₁_dyad ×ˢ Jp).card : ℝ) * ∑ v ∈ S₁_dyad ×ˢ Jp, (F v.1 v.2) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (S₁_dyad ×ˢ Jp) (fun _ => (1 : ℝ))
      (fun v => |F v.1 v.2|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h1
    exact h1
  have hcard_le : ((S₁_dyad ×ˢ Jp).card : ℝ) ≤ (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) := by
    rw [Finset.card_product, Nat.cast_mul]
    have hc1 : S₁_dyad.card ≤ 2 * D₁ := by
      calc S₁_dyad.card ≤ (Finset.Icc D₁ (2 * D₁)).card := Finset.card_filter_le _ _
        _ ≤ 2 * D₁ := by simp only [Nat.card_Icc]; omega
    have hc2 : Jp.card ≤ Q₂ - Q₁ := by
      calc Jp.card ≤ (Finset.Ioc Q₁ Q₂).card := Finset.card_filter_le _ _
        _ = Q₂ - Q₁ := by simp [Nat.card_Ioc]
    calc (S₁_dyad.card : ℝ) * (Jp.card : ℝ)
        ≤ ((2 * D₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) := by gcongr
      _ = (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) := by push_cast; ring
  have hbump_maj : ∑ v ∈ S₁_dyad ×ˢ Jp, (F v.1 v.2) ^ 2 ≤
      ∑ d₁ ∈ D₁_supp, SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
        ∑ m ∈ Finset.Icc 1 (2 * Q₂), SwitchSqrt.bumpFun (((m : ℝ) - Q₀) / (L_Q : ℝ)) *
          (F d₁ m) ^ 2 := by
    rw [Finset.sum_product]
    have hD_sub : S₁_dyad ⊆ D₁_supp := by
      intro d₁ hd₁
      have h1 := Finset.mem_filter.mp hd₁
      have hI := Finset.mem_Icc.mp h1.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1.2.1, h1.2.2.2⟩
    have hJ_sub : Jp ⊆ Finset.Icc 1 (2 * Q₂) := by
      intro q hq
      have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hd1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁
    have hLQ_pos : (0 : ℝ) < (L_Q : ℝ) := by
      dsimp [L_Q]; exact_mod_cast (show 0 < Q₂ - Q₁ by omega)
    calc ∑ d₁ ∈ S₁_dyad, ∑ q ∈ Jp, (F d₁ q) ^ 2
        = ∑ d₁ ∈ S₁_dyad, SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
            ∑ q ∈ Jp, SwitchSqrt.bumpFun (((q : ℝ) - Q₀) / (L_Q : ℝ)) * (F d₁ q) ^ 2 := by
          apply Finset.sum_congr rfl
          intro d₁ hd₁
          have hI1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1
          have hb1 : SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) = 1 := by
            apply SwitchSqrt.bumpFun_eq_one
            · rw [one_le_div hd1_pos]; exact_mod_cast hI1.1
            · rw [div_le_iff₀ hd1_pos]
              have : (d₁ : ℝ) ≤ ((2 * D₁ : ℕ) : ℝ) := by exact_mod_cast hI1.2
              push_cast at this; linarith
          rw [hb1, one_mul]
          apply Finset.sum_congr rfl
          intro q hq
          have hIq := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
          have hb2 : SwitchSqrt.bumpFun (((q : ℝ) - Q₀) / (L_Q : ℝ)) = 1 := by
            apply SwitchSqrt.bumpFun_eq_one
            · rw [one_le_div hLQ_pos]; dsimp [Q₀]
              have : (Q₁ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hIq.1.le
              linarith
            · rw [div_le_iff₀ hLQ_pos]; dsimp [Q₀, L_Q]
              have hq_le : (q : ℝ) ≤ (Q₂ : ℝ) := by exact_mod_cast hIq.2
              have hQ_le : (Q₁ : ℝ) ≤ (Q₂ : ℝ) := by exact_mod_cast hQ.le
              rw [Nat.cast_sub hQ.le]
              linarith
          rw [hb2, one_mul]
      _ ≤ ∑ d₁ ∈ S₁_dyad, SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
            ∑ m ∈ Finset.Icc 1 (2 * Q₂),
              SwitchSqrt.bumpFun (((m : ℝ) - Q₀) / (L_Q : ℝ)) * (F d₁ m) ^ 2 := by
          apply Finset.sum_le_sum
          intro d₁ _
          apply mul_le_mul_of_nonneg_left _ (SwitchSqrt.bumpFun_nonneg _)
          exact Finset.sum_le_sum_of_subset_of_nonneg hJ_sub (fun m _ _ =>
            mul_nonneg (SwitchSqrt.bumpFun_nonneg _) (sq_nonneg _))
      _ ≤ ∑ d₁ ∈ D₁_supp, SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
            ∑ m ∈ Finset.Icc 1 (2 * Q₂),
              SwitchSqrt.bumpFun (((m : ℝ) - Q₀) / (L_Q : ℝ)) * (F d₁ m) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hD_sub (fun d₁ _ _ =>
            mul_nonneg (SwitchSqrt.bumpFun_nonneg _)
              (Finset.sum_nonneg fun m _ =>
                mul_nonneg (SwitchSqrt.bumpFun_nonneg _) (sq_nonneg _)))
  have hnn_lhs : 0 ≤ ∑ d₁ ∈ S₁_dyad,
      |α d₁ * ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁),
        β d₂ * discN (SwitchSqrt.primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) N (d₁ * d₂)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc (∑ d₁ ∈ S₁_dyad,
          |α d₁ * ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁),
            β d₂ * discN (SwitchSqrt.primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) N (d₁ * d₂)|) ^ 2
      ≤ (M_α * ∑ v ∈ S₁_dyad ×ˢ Jp, |F v.1 v.2|) ^ 2 :=
        pow_le_pow_left₀ hnn_lhs hpull_α 2
    _ = M_α ^ 2 * (∑ v ∈ S₁_dyad ×ˢ Jp, |F v.1 v.2|) ^ 2 := by ring
    _ ≤ M_α ^ 2 * (((S₁_dyad ×ˢ Jp).card : ℝ) * ∑ v ∈ S₁_dyad ×ˢ Jp, (F v.1 v.2) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg M_α)
    _ ≤ M_α ^ 2 * (((2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ)) *
          ∑ d₁ ∈ D₁_supp, SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
            ∑ m ∈ Finset.Icc 1 (2 * Q₂), SwitchSqrt.bumpFun (((m : ℝ) - Q₀) / (L_Q : ℝ)) *
              (F d₁ m) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg M_α)
        exact mul_le_mul hcard_le hbump_maj
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by dsimp [F]; ring

end WeakChen17693
