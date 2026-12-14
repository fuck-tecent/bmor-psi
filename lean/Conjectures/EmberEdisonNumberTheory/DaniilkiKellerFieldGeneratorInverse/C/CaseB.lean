import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.C.CaseA

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/C/CaseB.lean
-/

open Polynomial

namespace RationalFibre.C2

lemma lt_mul_of_one_lt' {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {x y : Γ} (hx : x ≠ 0)
    (hy : 1 < y) : x < x * y := by
  by_contra h
  push Not at h
  have := mul_le_mul' (le_refl x⁻¹) h
  rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul] at this
  exact absurd hy (not_lt.2 this)

 
lemma pow_eq_zpow_of {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {γ a x : Γ} (hγ : γ ≠ 0)
    {q : ℕ} {d e f : ℤ} (ha : a ^ q = γ ^ d) (hx : x = γ ^ e * a ^ f) :
    x ^ q = γ ^ ((q : ℤ) * e + d * f) := by
  have h1 : (a ^ f) ^ q = γ ^ (d * f) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha, ← zpow_mul]
  have h2 : (γ ^ e) ^ q = γ ^ ((q : ℤ) * e) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  rw [hx, mul_pow, h1, h2, ← zpow_add₀ hγ]

variable {Ω : Type*} [Field Ω] (A : ValuationSubring Ω)

lemma natCast_mem' (l : ℕ) : (l : Ω) ∈ A := by
  induction l with
  | zero => simpa using A.zero_mem
  | succ k ih => push_cast; exact A.add_mem _ _ ih A.one_mem

theorem caseB [IsAlgClosed Ω] [CharZero (IsLocalRing.ResidueField A)]
    (p : Ω[X]) (n : ℕ) {π : Ω} (hπ0 : π ≠ 0) (hπ : A.valuation π < 1) (ν : ℕ → ℤ)
    (hν : ∀ j, p.coeff j ≠ 0 → A.valuation (p.coeff j) = A.valuation π ^ ν j)
    (hCV : ∀ θ : Ω, θ ≠ 0 → (X * derivative p - C (n : Ω) * p).eval θ = 0 →
      A.valuation (p.eval θ / θ ^ n) ≤ 1)
    {is js : ℕ} (hisn : is < n) (hnjs : n < js)
    (his : p.coeff is ≠ 0) (hjs : p.coeff js ≠ 0) (hn : p.coeff n ≠ 0) (hνn : ν n < 0)
    (hD : ∀ l, p.coeff l ≠ 0 → l ≠ n →
      0 ≤ ((js : ℤ) - is) * (ν l - ν js) + ((l : ℤ) - js) * (ν is - ν js))
    (hDn : ((js : ℤ) - is) * (ν n - ν js) + ((n : ℤ) - js) * (ν is - ν js) < 0) : False := by
  classical
  set v := A.valuation with hvdef
  set γ := v π with hγdef
  have hγ0 : γ ≠ 0 := (Valuation.ne_zero_iff _).2 hπ0
  have hγpos : 0 < γ := zero_lt_iff.2 hγ0
  set q := js - is with hqdef
  have hq0 : q ≠ 0 := by omega
  have hqZ : (q : ℤ) = (js : ℤ) - is := by rw [hqdef]; push_cast [Nat.cast_sub (by omega : is ≤ js)]; ring
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (p.coeff is / p.coeff js) (Nat.pos_of_ne_zero hq0)
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow hq0] at hw
    exact div_ne_zero his hjs hw.symm
  set a := v w with hadef
  have ha0 : a ≠ 0 := (Valuation.ne_zero_iff _).2 hw0
  have haq : a ^ q = γ ^ (ν is - ν js) := by
    rw [hadef, ← map_pow, hw, map_div₀, hν is his, hν js hjs, zpow_sub₀ hγ0]
  set c := p.coeff js * w ^ js with hcdef
  have hc0 : c ≠ 0 := mul_ne_zero hjs (pow_ne_zero _ hw0)
  clear_value c
  set P1 := C c⁻¹ * p.comp (C w * X) with hP1def
  have hP1coeff : ∀ l, P1.coeff l = c⁻¹ * (p.coeff l * w ^ l) := by
    intro l; rw [hP1def, coeff_C_mul, comp_C_mul_X_coeff]
  
  have hvP1 : ∀ l, p.coeff l ≠ 0 → v (P1.coeff l) = γ ^ (ν l - ν js) * a ^ ((l : ℤ) - js) := by
    intro l hl
    rw [hP1coeff, map_mul, map_inv₀, hcdef, map_mul, map_mul, map_pow, map_pow, hν l hl, hν js hjs,
      zpow_sub₀ hγ0, zpow_sub₀ ha0, zpow_natCast, zpow_natCast, ← hadef, mul_inv, div_eq_mul_inv,
      div_eq_mul_inv]
    simp only [mul_comm, mul_assoc, mul_left_comm]
  have hpow : ∀ l, p.coeff l ≠ 0 → v (P1.coeff l) ^ q =
      γ ^ (((js : ℤ) - is) * (ν l - ν js) + ((l : ℤ) - js) * (ν is - ν js)) := by
    intro l hl
    rw [pow_eq_zpow_of hγ0 haq (hvP1 l hl), hqZ]
    ring_nf
  have hint : ∀ l, l ≠ n → v (P1.coeff l) ≤ 1 := by
    intro l hln
    by_cases hl : p.coeff l = 0
    · rw [hP1coeff, hl, zero_mul, mul_zero, map_zero]; exact zero_le'
    · rw [← pow_le_one_iff hq0, hpow l hl]
      exact (zpow_le_one_iff_right_of_lt_one₀ hγpos hπ).2 (hD l hl hln)
  have hbig : 1 < v (P1.coeff n) := by
    by_contra h
    push Not at h
    have h1 : v (P1.coeff n) ^ q ≤ 1 := pow_le_one₀ zero_le' h
    rw [hpow n hn] at h1
    exact absurd h1 (not_le.2 ((one_lt_zpow_iff_right_of_lt_one₀ hγpos hπ).2 hDn))
  have hP1is : P1.coeff is = 1 := by
    rw [hP1coeff, hcdef]
    have hp : p.coeff is = w ^ q * p.coeff js := by rw [hw]; field_simp
    have hwjs : w ^ js = w ^ is * w ^ q := by rw [← pow_add]; congr 1; omega
    rw [hp, hwjs]
    field_simp
  have hP1js : P1.coeff js = 1 := by rw [hP1coeff, ← hcdef, inv_mul_cancel₀ hc0]
  
  set T := X * derivative P1 - C (n : Ω) * P1 with hTdef
  have hTcoeff : ∀ l, T.coeff l = ((l : Ω) - n) * P1.coeff l := fun l => coeff_X_mul_derivative_sub P1 n l
  have hTint : ∀ l, T.coeff l ∈ A := by
    intro l
    rw [hTcoeff]
    by_cases hln : l = n
    · rw [hln, sub_self, zero_mul]; exact A.zero_mem
    · exact A.mul_mem _ _ (A.sub_mem (natCast_mem' A l) (natCast_mem' A n))
        ((A.valuation_le_one_iff _).1 (hint l hln))
  obtain ⟨TA, hTA⟩ := exists_lift' A T hTint
  have hTAcoeff : ∀ l, ((TA.coeff l : A) : Ω) = T.coeff l := by
    intro l; rw [← hTA, coeff_map]; rfl
  set res := IsLocalRing.residue A with hresdef
  have hTAres : ∀ l, p.coeff l ≠ 0 → P1.coeff l = 1 →
      (TA.map res).coeff l = (l : IsLocalRing.ResidueField A) - n := by
    intro l _ h1
    rw [coeff_map]
    have : TA.coeff l = (l : A) - n := by
      apply Subtype.ext
      rw [hTAcoeff, hTcoeff, h1, mul_one]
      push_cast; rfl
    rw [this, map_sub, map_natCast, map_natCast]
  have hTis : (TA.map res).coeff is ≠ 0 := by
    rw [hTAres is his hP1is]; exact sub_ne_zero.2 (Nat.cast_injective.ne (by omega))
  have hTjs : (TA.map res).coeff js ≠ 0 := by
    rw [hTAres js hjs hP1js]; exact sub_ne_zero.2 (Nat.cast_injective.ne (by omega))
  haveI := residue_isAlgClosed A
  obtain ⟨σ, hσ0, hσ⟩ := exists_ne_zero_root (TA.map res) (by omega : is < js) hTis hTjs
  have hT0 : TA.map res ≠ 0 := by intro h; rw [h, coeff_zero] at hTis; exact hTis rfl
  obtain ⟨s, hsroot, hsres⟩ := exists_root_lift A TA hT0 hσ
  have hsv : v (s : Ω) = 1 := valuation_of_residue_ne_zero A (by rw [hsres]; exact hσ0)
  have hs0 : (s : Ω) ≠ 0 := by intro h; rw [h, map_zero] at hsv; exact zero_ne_one hsv
  rw [hTA] at hsroot
  
  set θ := w * (s : Ω) with hθdef
  have hθ0 : θ ≠ 0 := mul_ne_zero hw0 hs0
  have hTeval : T.eval (s : Ω) = c⁻¹ * (X * derivative p - C (n : Ω) * p).eval θ := by
    rw [hTdef, hP1def]
    simp only [eval_sub, eval_mul, eval_C, eval_X, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_comp, eval_comp, derivative_X, mul_one, eval_natCast]
    rw [hθdef]; ring
  have hcrit : (X * derivative p - C (n : Ω) * p).eval θ = 0 := by
    rw [hsroot] at hTeval
    exact (mul_eq_zero.1 hTeval.symm).resolve_left (inv_ne_zero hc0)
  have hCVθ := hCV θ hθ0 hcrit
  
  set Q := P1 - C (P1.coeff n) * X ^ n with hQdef
  have hQint : ∀ l, Q.coeff l ∈ A := by
    intro l
    rw [hQdef, coeff_sub, coeff_C_mul_X_pow]
    split_ifs with hln
    · rw [hln, sub_self]; exact A.zero_mem
    · rw [sub_zero]; exact (A.valuation_le_one_iff _).1 (hint l hln)
  obtain ⟨QA, hQA⟩ := exists_lift' A Q hQint
  have hQs : v (Q.eval (s : Ω)) ≤ 1 := by
    rw [← hQA, eval_map_coe]; exact (A.valuation_le_one_iff _).2 (QA.eval s).2
  have hpθ : p.eval θ = c * P1.eval (s : Ω) := by
    rw [hP1def, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X, ← mul_assoc, mul_inv_cancel₀ hc0,
      one_mul]
  have hP1n : P1.coeff n * c * (w ^ n)⁻¹ = p.coeff n := by
    rw [hP1coeff]; field_simp
  have hφ : p.eval θ / θ ^ n = p.coeff n + (c / θ ^ n) * Q.eval (s : Ω) := by
    have hQe : P1.eval (s : Ω) = Q.eval (s : Ω) + P1.coeff n * (s : Ω) ^ n := by
      simp only [hQdef, eval_sub, eval_mul, eval_C, eval_pow, eval_X]; ring
    rw [hpθ, hQe, ← hP1n, hθdef]
    field_simp
    ring
  
  have hvpn : v (p.coeff n) = v (c / w ^ n) * v (P1.coeff n) := by
    rw [← hP1n, map_mul, map_mul, map_div₀, map_inv₀, div_eq_mul_inv]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hcw0 : v (c / w ^ n) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero hc0 (pow_ne_zero _ hw0))
  have hsmall : v ((c / θ ^ n) * Q.eval (s : Ω)) < v (p.coeff n) := by
    rw [hvpn]
    have hθn : v (θ ^ n) = v (w ^ n) := by
      rw [hθdef, mul_pow, map_mul, map_pow v (s : Ω), hsv, one_pow, mul_one]
    calc v ((c / θ ^ n) * Q.eval (s : Ω)) = v (c / w ^ n) * v (Q.eval (s : Ω)) := by
          simp only [map_mul, map_div₀, hθn]
      _ ≤ v (c / w ^ n) * 1 := mul_le_mul' le_rfl hQs
      _ = v (c / w ^ n) := mul_one _
      _ < v (c / w ^ n) * v (P1.coeff n) := lt_mul_of_one_lt' hcw0 hbig
  rw [hφ, Valuation.map_add_eq_of_lt_left _ hsmall, hν n hn] at hCVθ
  exact absurd hCVθ (not_le.2 ((one_lt_zpow_iff_right_of_lt_one₀ hγpos hπ).2 hνn))

end RationalFibre.C2
