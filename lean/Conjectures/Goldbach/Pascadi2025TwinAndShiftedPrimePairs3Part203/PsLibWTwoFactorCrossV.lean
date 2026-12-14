import Mathlib
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibWTwoFactorSmoothDiag

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.TwoFactorCrossV
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset BigOperators
open scoped FourierTransform ComplexConjugate Classical

namespace WeakChen17693

/-! ### Cross Terms `T_V` (`V₁` and `V₂`) via Möbius Reciprocity & `d / φ(d)` Identity -/

/-- Exact finite additive character orthogonality:
`∑ j ∈ Finset.range f, eC ((h * j) / f) = if (f : ℤ) ∣ h then (f : ℂ) else 0`. -/
lemma sum_range_eC_div_eq {f : ℕ} (hf : 1 ≤ f) (h : ℤ) :
    (∑ j ∈ Finset.range f, SwitchSqrt.eC (((h : ℝ) * (j : ℝ)) / (f : ℝ))) =
      if ((f : ℤ) ∣ h) then (f : ℂ) else 0 := by
  have hfR_ne : (f : ℝ) ≠ 0 := by exact_mod_cast (show f ≠ 0 by omega)
  by_cases hdvd : (f : ℤ) ∣ h
  · rw [ite_eq_left hdvd]
    obtain ⟨m, rfl⟩ := hdvd
    have h1 : ∀ j ∈ Finset.range f,
        SwitchSqrt.eC ((((((f : ℤ) * m : ℤ)) : ℝ) * (j : ℝ)) / (f : ℝ)) = 1 := by
      intro j _
      rw [← SwitchSqrt.eC_zero]
      apply SwitchSqrt.eC_eq_of_int_sub (k := m * (j : ℤ))
      push_cast
      field_simp [hfR_ne]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hdvd]
    set ζ : ℂ := SwitchSqrt.eC ((h : ℝ) / (f : ℝ))
    have hpow : ∀ j : ℕ, ζ ^ j = SwitchSqrt.eC (((h : ℝ) * (j : ℝ)) / (f : ℝ)) := by
      intro j
      induction j with
      | zero => simp [SwitchSqrt.eC_zero]
      | succ j ih =>
        rw [pow_succ, ih, ← SwitchSqrt.eC_add]
        congr 1; push_cast; ring
    have hζ_f : ζ ^ f = 1 := by
      rw [hpow f, ← SwitchSqrt.eC_zero]
      apply SwitchSqrt.eC_eq_of_int_sub (k := h)
      field_simp [hfR_ne]; ring
    have hζ_ne1 : ζ ≠ 1 := by
      intro heq
      unfold ζ SwitchSqrt.eC at heq
      rw [Complex.exp_eq_one_iff] at heq
      obtain ⟨m, hm⟩ := heq
      have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
      have h_eq_m : (((h : ℝ) / (f : ℝ) : ℝ) : ℂ) = (m : ℂ) := by
        apply mul_right_cancel₀ h2pi_ne
        calc (((h : ℝ) / (f : ℝ) : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I)
            = ((2 * Real.pi * ((h : ℝ) / (f : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          _ = (m : ℂ) * (2 * ↑Real.pi * Complex.I) := hm
          _ = (m : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I) := by push_cast; rfl
      have hR : (h : ℝ) / (f : ℝ) = (m : ℝ) := by exact_mod_cast h_eq_m
      have hmulR : (h : ℝ) = ((f : ℤ) * m : ℤ) := by
        rw [div_eq_iff hfR_ne] at hR
        push_cast; linarith
      have hmulZ : h = (f : ℤ) * m := by exact_mod_cast hmulR
      exact hdvd ⟨m, hmulZ⟩
    have hcongr : (∑ j ∈ Finset.range f, SwitchSqrt.eC (((h : ℝ) * (j : ℝ)) / (f : ℝ))) =
        ∑ j ∈ Finset.range f, ζ ^ j := by
      apply Finset.sum_congr rfl; intro j _; exact (hpow j).symm
    rw [hcongr]
    have hgeom : (∑ j ∈ Finset.range f, ζ ^ j) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hζ_f, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)

/-- Exact Möbius + Bezout reciprocity evaluation of the cross-term character sum in `V₁`. -/
theorem chatV_mobius_reciprocity
    {N d₁ d₂ d₃ r₁ : ℕ} (h : ℤ)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd₃ : 1 ≤ d₃) (hr₁ : 1 ≤ r₁)
    (_hcop12 : Nat.Coprime d₁ d₂) (hcop13 : Nat.Coprime d₁ d₃)
    (_hsq2 : Squarefree d₂) (hsq3 : Squarefree d₃)
    (hr_cop : Nat.Coprime r₁ (d₁ * d₂ * d₃)) :
    let g := Nat.gcd d₂ d₃
    let d₂p := d₂ / g
    let d₃p := d₃ / g
    let L := d₁ * (g * d₂p * d₃p)
    (∑ a ∈ (Finset.range L).filter
        (fun a => (a * r₁) % (d₁ * d₂) = N % (d₁ * d₂) ∧ Nat.Coprime a d₃p),
      SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))) =
    SwitchSqrt.eC (((h : ℝ) * (N : ℝ)) / ((L : ℝ) * (r₁ : ℝ))) *
      ∑ f' ∈ d₃p.divisors,
        let f := d₃p / f'
        if ((f : ℤ) ∣ h) then
          (ArithmeticFunction.moebius f' : ℂ) * (f : ℂ) *
            SwitchSqrt.eC ((((-(h / (f : ℤ)) * (N : ℤ) : ℤ) : ℝ) *
              (zmodInvNat (f' * r₁) (d₂ * d₁) : ℝ)) / ((f' * r₁ : ℕ) : ℝ))
        else 0 := by
  intro g d₂p d₃p L
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left d₃ hd₂
  have hd2_eq : g * d₂p = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ d₃)
  have hd3_eq : g * d₃p = d₃ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₂ d₃)
  have hd3p_pos : 1 ≤ d₃p := Nat.div_pos (Nat.le_of_dvd hd₃ (Nat.gcd_dvd_right d₂ d₃)) hg_pos
  have hcop_23 : Nat.Coprime d₂p d₃p := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop_g3 : Nat.Coprime g d₃p := (Nat.squarefree_mul_iff.mp (hd3_eq.symm ▸ hsq3)).1
  have hcop_d2_3p : Nat.Coprime d₂ d₃p := by rw [← hd2_eq]; exact hcop_g3.mul_left hcop_23
  have hcop_1_3p : Nat.Coprime d₁ d₃p :=
    Nat.Coprime.coprime_dvd_right ⟨g, by rw [mul_comm, hd3_eq]⟩ hcop13
  set q₁ := d₁ * d₂
  have hq₁_pos : 1 ≤ q₁ := Nat.mul_pos hd₁ hd₂
  have hcop_q1_3p : Nat.Coprime q₁ d₃p := hcop_1_3p.mul_left hcop_d2_3p
  have hL_eq : L = q₁ * d₃p := by dsimp [L, q₁]; rw [← hd2_eq]; ring
  have hr_q1 : Nat.Coprime r₁ q₁ :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_right (d₁ * d₂) d₃) hr_cop
  have hmob_expand :
      (∑ a ∈ (Finset.range L).filter
          (fun a => (a * r₁) % q₁ = N % q₁ ∧ Nat.Coprime a d₃p),
        SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))) =
      ∑ f' ∈ d₃p.divisors, (ArithmeticFunction.moebius f' : ℂ) *
        ∑ a ∈ (Finset.range L).filter (fun a => (a * r₁) % q₁ = N % q₁ ∧ f' ∣ a),
          SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)) := by
    have h1 : (Finset.range L).filter (fun a => (a * r₁) % q₁ = N % q₁ ∧ Nat.Coprime a d₃p) =
        ((Finset.range L).filter (fun a => (a * r₁) % q₁ = N % q₁)).filter
          (fun a => Nat.Coprime a d₃p) := by
      ext a; simp only [Finset.mem_filter]; tauto
    rw [h1, Finset.sum_filter (s := (Finset.range L).filter (fun a => (a * r₁) % q₁ = N % q₁))]
    have h2 : ∀ a ∈ (Finset.range L).filter (fun a => (a * r₁) % q₁ = N % q₁),
        (if Nat.Coprime a d₃p then SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)) else 0) =
        ∑ f' ∈ d₃p.divisors,
          if f' ∣ a then
            (ArithmeticFunction.moebius f' : ℂ) * SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))
          else 0 := by
      intro a _
      have hm := congrArg (· * SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)))
        (sum_moebius_divisors_gcd_eq (d := a) hd3p_pos)
      rw [Finset.sum_mul] at hm
      calc (if Nat.Coprime a d₃p then SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)) else 0)
          = (if Nat.Coprime a d₃p then (1 : ℂ) else 0) *
              SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)) := by
            by_cases hc : Nat.Coprime a d₃p <;> simp [hc]
        _ = ∑ f' ∈ d₃p.divisors,
              (if f' ∣ a then (ArithmeticFunction.moebius f' : ℂ) else 0) *
                SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)) := hm.symm
        _ = ∑ f' ∈ d₃p.divisors,
              if f' ∣ a then
                (ArithmeticFunction.moebius f' : ℂ) * SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))
              else 0 := by
            apply Finset.sum_congr rfl; intro f' _; by_cases hf' : f' ∣ a <;> simp [hf']
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro f' _
    rw [Finset.mul_sum, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext a; simp only [Finset.mem_filter]; tauto
  change (∑ a ∈ (Finset.range L).filter (fun a => (a * r₁) % q₁ = N % q₁ ∧ Nat.Coprime a d₃p),
      SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))) = _
  rw [hmob_expand, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f' hf'_mem
  have hf'_dvd : f' ∣ d₃p := (Nat.mem_divisors.mp hf'_mem).1
  have hf'_pos : 1 ≤ f' := Nat.pos_of_dvd_of_pos hf'_dvd hd3p_pos
  set f := d₃p / f'
  have hff_eq : f' * f = d₃p := Nat.mul_div_cancel' hf'_dvd
  have hf_pos : 1 ≤ f := Nat.div_pos (Nat.le_of_dvd hd3p_pos hf'_dvd) hf'_pos
  have hL_ff : L = f' * (q₁ * f) := by rw [hL_eq, ← hff_eq]; ring
  have hcop_f'_q1 : Nat.Coprime f' q₁ :=
    (Nat.Coprime.coprime_dvd_right hf'_dvd hcop_q1_3p).symm
  have hcop_fr_q1 : Nat.Coprime (f' * r₁) q₁ := hcop_f'_q1.mul_left hr_q1
  have hsub_b :
      (∑ a ∈ (Finset.range L).filter (fun a => (a * r₁) % q₁ = N % q₁ ∧ f' ∣ a),
        SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))) =
      ∑ b ∈ (Finset.range (q₁ * f)).filter (fun b => (b * (f' * r₁)) % q₁ = N % q₁),
        SwitchSqrt.eC (((h : ℝ) * (b : ℝ)) / ((q₁ * f : ℕ) : ℝ)) := by
    symm
    refine Finset.sum_bij (fun b _ => f' * b) ?_ ?_ ?_ ?_
    · intro b hb
      have hb_f := Finset.mem_filter.mp hb
      have hb_lt : b < q₁ * f := Finset.mem_range.mp hb_f.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, dvd_mul_right f' b⟩
      · rw [hL_ff]; exact Nat.mul_lt_mul_of_pos_left hb_lt hf'_pos
      · rw [show f' * b * r₁ = b * (f' * r₁) by ring]; exact hb_f.2
    · intro b₁ _ b₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hf'_pos heq
    · intro a ha
      have ha_f := Finset.mem_filter.mp ha
      obtain ⟨b, rfl⟩ := ha_f.2.2
      have ha_lt : f' * b < f' * (q₁ * f) := hL_ff ▸ Finset.mem_range.mp ha_f.1
      have hb_lt : b < q₁ * f := lt_of_mul_lt_mul_left ha_lt (Nat.zero_le f')
      refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt, ?_⟩, rfl⟩
      rw [show b * (f' * r₁) = f' * b * r₁ by ring]; exact ha_f.2.1
    · intro b _
      congr 1
      have hf'R : (f' : ℝ) ≠ 0 := by exact_mod_cast (show f' ≠ 0 by omega)
      have hqfR : ((q₁ * f : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (show q₁ * f ≠ 0 by exact (Nat.mul_pos hq₁_pos hf_pos).ne')
      rw [hL_ff]; push_cast; field_simp [hf'R, hqfR]
  set b₀ := congSol q₁ N (f' * r₁)
  have hb₀_lt : b₀ < q₁ := congSol_lt hq₁_pos N (f' * r₁)
  have hsub_j :
      (∑ b ∈ (Finset.range (q₁ * f)).filter (fun b => (b * (f' * r₁)) % q₁ = N % q₁),
        SwitchSqrt.eC (((h : ℝ) * (b : ℝ)) / ((q₁ * f : ℕ) : ℝ))) =
      SwitchSqrt.eC (((h : ℝ) * (b₀ : ℝ)) / ((q₁ * f : ℕ) : ℝ)) *
        ∑ j ∈ Finset.range f, SwitchSqrt.eC (((h : ℝ) * (j : ℝ)) / (f : ℝ)) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun j _ => b₀ + q₁ * j) ?_ ?_ ?_ ?_
    · intro j hj
      have hj_lt : j < f := Finset.mem_range.mp hj
      have hlt : b₀ + q₁ * j < q₁ * f := by
        calc b₀ + q₁ * j < q₁ + q₁ * j := Nat.add_lt_add_right hb₀_lt _
          _ = q₁ * (j + 1) := by ring
          _ ≤ q₁ * f := Nat.mul_le_mul_left q₁ (by omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_⟩
      have hmod : (b₀ + q₁ * j) % q₁ = b₀ := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb₀_lt]
      rw [← Nat.mod_mul_mod, hmod]
      exact (congSol_spec hq₁_pos hcop_fr_q1 hb₀_lt).mpr rfl
    · intro j₁ _ j₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hq₁_pos (Nat.add_left_cancel heq)
    · intro b hb
      have hb_f := Finset.mem_filter.mp hb
      have hb_lt : b < q₁ * f := Finset.mem_range.mp hb_f.1
      have hmod : b % q₁ = b₀ :=
        (congSol_spec hq₁_pos hcop_fr_q1 (Nat.mod_lt b hq₁_pos)).mp
          (by rw [Nat.mod_mul_mod]; exact hb_f.2)
      have hj_lt : b / q₁ < f := (Nat.div_lt_iff_lt_mul hq₁_pos).mpr (by rwa [mul_comm])
      refine ⟨b / q₁, Finset.mem_range.mpr hj_lt, ?_⟩
      have hdm := Nat.mod_add_div b q₁
      rw [hmod] at hdm; exact hdm
    · intro j _
      rw [← SwitchSqrt.eC_add]
      congr 1
      have hqR : (q₁ : ℝ) ≠ 0 := by exact_mod_cast (show q₁ ≠ 0 by omega)
      have hfR : (f : ℝ) ≠ 0 := by exact_mod_cast (show f ≠ 0 by omega)
      push_cast; field_simp [hqR, hfR]
  rw [hsub_b, hsub_j, sum_range_eC_div_eq hf_pos h]
  dsimp only
  by_cases hdvd : (f : ℤ) ∣ h
  · rw [ite_eq_left hdvd, ite_eq_left hdvd]
    set h' : ℤ := h / (f : ℤ)
    have hh_eq : h = (f : ℤ) * h' := (Int.mul_ediv_cancel' hdvd).symm
    let _ : NeZero q₁ := ⟨by omega⟩
    have hfr_pos : 1 ≤ f' * r₁ := Nat.mul_pos hf'_pos hr₁
    let _ : NeZero (f' * r₁) := ⟨by omega⟩
    set fr : ℕ := f' * r₁
    have hphase_b0 :
        SwitchSqrt.eC (((h : ℝ) * (b₀ : ℝ)) / ((q₁ * f : ℕ) : ℝ)) =
        SwitchSqrt.eC ((((h' * (N : ℤ) : ℤ) : ℝ) *
          (((fr : ZMod q₁)⁻¹).val : ℝ)) / (q₁ : ℝ)) := by
      have hfR : (f : ℝ) ≠ 0 := by exact_mod_cast (show f ≠ 0 by omega)
      have hqR : (q₁ : ℝ) ≠ 0 := by exact_mod_cast (show q₁ ≠ 0 by omega)
      have h1 : ((h : ℝ) * (b₀ : ℝ)) / ((q₁ * f : ℕ) : ℝ) =
          ((h' : ℝ) * (b₀ : ℝ)) / (q₁ : ℝ) := by
        rw [hh_eq]; push_cast; field_simp [hfR, hqR]
      rw [h1]
      set u_inv : ℕ := ((fr : ZMod q₁)⁻¹).val
      have hdvd_q1 : (q₁ : ℤ) ∣ ((b₀ : ℤ) - (N : ℤ) * (u_inv : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have hu_z : (u_inv : ZMod q₁) = (fr : ZMod q₁)⁻¹ := ZMod.natCast_zmod_val _
        have hb_z : (b₀ : ZMod q₁) = (N : ZMod q₁) * (fr : ZMod q₁)⁻¹ := by
          dsimp [b₀, fr]
          unfold congSol
          split_ifs with h0
          · omega
          · exact ZMod.natCast_zmod_val _
        rw [hb_z, hu_z, sub_self]
      obtain ⟨z, hz⟩ := hdvd_q1
      apply SwitchSqrt.eC_eq_of_int_sub (k := h' * z)
      have hzR : (b₀ : ℝ) - (N : ℝ) * (u_inv : ℝ) = (q₁ : ℝ) * (z : ℝ) := by
        exact_mod_cast hz
      push_cast
      field_simp [hqR]
      linear_combination (h' : ℝ) * hzR
    rw [hphase_b0]
    have hrec := SwitchSqrt.bezout_reciprocity_eC hfr_pos hq₁_pos hcop_fr_q1 (h' * (N : ℤ))
    change _ at hrec
    rw [hrec]
    have hsm_eq :
        (((h' * (N : ℤ) : ℤ) : ℝ)) / ((fr : ℝ) * (q₁ : ℝ)) =
        ((h : ℝ) * (N : ℝ)) / ((L : ℝ) * (r₁ : ℝ)) := by
      have hfR : (f : ℝ) ≠ 0 := by exact_mod_cast (show f ≠ 0 by omega)
      have hf'R : (f' : ℝ) ≠ 0 := by exact_mod_cast (show f' ≠ 0 by omega)
      have hqR : (q₁ : ℝ) ≠ 0 := by exact_mod_cast (show q₁ ≠ 0 by omega)
      have hrR : (r₁ : ℝ) ≠ 0 := by exact_mod_cast (show r₁ ≠ 0 by omega)
      dsimp [fr]
      rw [hL_ff, hh_eq]
      push_cast
      field_simp [hfR, hf'R, hqR, hrR]
    have hkl_eq :
        ((((q₁ : ZMod fr)⁻¹).val : ℕ) : ℝ) =
        (zmodInvNat fr (d₂ * d₁) : ℝ) := by
      rw [zmodInvNat_eq fr (d₂ * d₁)]
      have hcomm : q₁ = d₂ * d₁ := by dsimp [q₁]; ring
      rw [hcomm]
    have hneg_R : -(((h' * (N : ℤ) : ℤ) : ℝ)) = ((-h' * (N : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    rw [hsm_eq, hkl_eq, hneg_R]
    dsimp only [fr]
    generalize SwitchSqrt.eC ((((-h' * (N : ℤ) : ℤ) : ℝ) *
      (zmodInvNat (f' * r₁) (d₂ * d₁) : ℝ)) / ((f' * r₁ : ℕ) : ℝ)) = E1
    generalize SwitchSqrt.eC (((h : ℝ) * (N : ℝ)) / ((L : ℝ) * (r₁ : ℝ))) = E2
    ring
  · rw [ite_eq_right hdvd, ite_eq_right hdvd]; simp

set_option maxHeartbeats 1600000 in
/-- `T_V1` (`h ≠ 0` cross term) bound via `chatV_mobius_reciprocity`,
`div_totient_eq_sum_sqfree_inv_totient`, and `smooth_d1_coprime_kloosterman_bound` (`p_div = true`). -/
theorem two_factor_V_bound :
    ∃ C_V : ℝ, 0 < C_V ∧
    ∀ (N R₁ R₂ Q₁ Q₂ D₁ B : ℕ) (S₂ : Finset ℕ) (Hfn : ℕ → ℕ)
      (β : ℕ → ℝ) (Q₀ M_β M_τ1 X_scale W_osc : ℝ),
      1 ≤ N → N < R₁ ^ 3 → 4 ≤ D₁ → 1 ≤ B → 6 * D₁ < R₁ → B < R₁ →
      R₁ < R₂ → Q₁ < Q₂ → 1 ≤ X_scale → 1 ≤ W_osc →
      0 ≤ M_β → (∀ d₂ ∈ S₂, |β d₂| ≤ M_β) →
      S₂ ⊆ (Finset.Icc 1 B).filter (fun d => Odd d ∧ Squarefree d ∧ Nat.Coprime d N) →
      0 ≤ M_τ1 →
      (∀ n ∈ Finset.Icc 1 (N * B ^ 2), (n.divisors.card : ℝ) ≤ M_τ1) →
      (∀ m_L ∈ Finset.Icc 1 (B ^ 2),
        (Hfn m_L : ℝ) ≤ (3 * (D₁ : ℝ) * (m_L : ℝ) / ((Q₂ - Q₁ : ℕ) : ℝ)) * X_scale ∧
        Hfn m_L < R₁) →
      (∀ r₁ ∈ (Finset.Ioc R₁ R₂).filter Nat.Prime,
        |Q₀ - (N : ℝ) / (r₁ : ℝ)| ≤ ((Q₂ - Q₁ : ℕ) : ℝ) * W_osc) →
      let Ip := (Finset.Ioc R₁ R₂).filter Nat.Prime
      let L_Q := Q₂ - Q₁
      let D₁_supp := (Finset.Icc 1 (3 * D₁)).filter (fun d₁ => Odd d₁ ∧ Nat.Coprime d₁ N)
      ‖∑ d₁ ∈ D₁_supp, ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
        ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
          ((β d₂ * β d₃ : ℝ) : ℂ) *
          (let g := Nat.gcd d₂ d₃
           let d₂p := d₂ / g
           let d₃p := d₃ / g
           let m_L := g * d₂p * d₃p
           let L := d₁ * m_L
           let Hset := (Finset.Icc (-(Hfn m_L : ℤ)) (Hfn m_L : ℤ)).filter (fun h : ℤ => h ≠ 0)
           (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) *
             (((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ) : ℝ) : ℂ) *
             ∑ h ∈ Hset,
               SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                 SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                 ∑ r₁ ∈ Ip,
                   ∑ a ∈ (Finset.range L).filter
                       (fun a => (a * r₁) % (d₁ * d₂) = N % (d₁ * d₂) ∧ Nat.Coprime a d₃p),
                     SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)))‖ ≤
        C_V * M_β ^ 2 * M_τ1 ^ 3 * X_scale ^ 3 * W_osc ^ 2 *
          (B : ℝ) ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ)) *
          (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
          (1 + Real.log (B : ℝ)) *
          (1 + Real.log ((3 * D₁ : ℕ) : ℝ)) *
          (2 * Real.log ((B * R₂ : ℕ) : ℝ) + 6) := by
  obtain ⟨C_sm, hCsm, hsm⟩ := smooth_d1_coprime_kloosterman_bound
  refine ⟨15000 * C_sm, by positivity, ?_⟩
  intro N R₁ R₂ Q₁ Q₂ D₁ B S₂ Hfn β Q₀ M_β M_τ1 X_scale W_osc
    hN hcube hD₁ hB h6D_R1 hB_R1 hR hQ hX hWosc hMβ hβ_bd hS₂_sub hMτ1 hτ1_bd hH_bd hQ0_bd
    Ip L_Q D₁_supp
  have hD₁_1 : 1 ≤ D₁ := by omega
  have hLQ_1 : 1 ≤ L_Q := by dsimp [L_Q]; omega
  set E_supp := (Finset.Icc 1 (3 * D₁)).filter Squarefree
  let mL_fn (d₂ d₃ : ℕ) : ℕ := Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)
  let Hset_fn (d₂ d₃ : ℕ) : Finset ℤ :=
    (Finset.Icc (-(Hfn (mL_fn d₂ d₃) : ℤ)) (Hfn (mL_fn d₂ d₃) : ℤ)).filter (fun h : ℤ => h ≠ 0)
  let d1TermV (d₂ d₃ f' : ℕ) (h : ℤ) (r₁ d₁ : ℕ) : ℂ :=
    ((1 / (d₁ : ℝ) : ℝ) : ℂ) *
      SwitchSqrt.weightKernel
        ((h : ℝ) * (L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ))
        ((h : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ))
        ((d₁ : ℝ) / (D₁ : ℝ)) *
      SwitchSqrt.eC ((((-(h / (((d₃ / Nat.gcd d₂ d₃) / f' : ℕ) : ℤ)) * (N : ℤ) : ℤ) : ℝ) *
        (zmodInvNat (f' * r₁) (d₂ * d₁) : ℝ)) / ((f' * r₁ : ℕ) : ℝ))
  let D1_filtV (d₂ d₃ e_φ f' : ℕ) : Finset ℕ :=
    (Finset.Icc 1 (3 * D₁)).filter
      (fun d₁ => Odd d₁ ∧ Nat.Coprime d₁ f' ∧ Nat.Coprime d₁ (N * d₂ * d₃) ∧ e_φ ∣ d₁)
  let pairTermV (d₂ d₃ : ℕ) : ℂ :=
    ((β d₂ * β d₃ : ℝ) : ℂ) *
      (((Ip.card : ℝ) / (d₃.totient : ℝ) : ℝ) : ℂ) *
      ((((L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ) : ℝ) : ℂ) *
        ∑ e_φ ∈ E_supp, (((1 : ℝ) / (e_φ.totient : ℝ) : ℝ) : ℂ) *
          ∑ f' ∈ (d₃ / Nat.gcd d₂ d₃).divisors,
            (ArithmeticFunction.moebius f' : ℂ) * (((d₃ / Nat.gcd d₂ d₃) / f' : ℕ) : ℂ) *
              ∑ h ∈ (Hset_fn d₂ d₃).filter (fun h => (((d₃ / Nat.gcd d₂ d₃) / f' : ℕ) : ℤ) ∣ h),
                ∑ r₁ ∈ Ip, ∑ d₁ ∈ D1_filtV d₂ d₃ e_φ f', d1TermV d₂ d₃ f' h r₁ d₁)
  have hswap :
      (∑ d₁ ∈ D₁_supp, ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
        ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
          ((β d₂ * β d₃ : ℝ) : ℂ) *
          (let g := Nat.gcd d₂ d₃
           let d₂p := d₂ / g
           let d₃p := d₃ / g
           let m_L := g * d₂p * d₃p
           let L := d₁ * m_L
           let Hset := (Finset.Icc (-(Hfn m_L : ℤ)) (Hfn m_L : ℤ)).filter (fun h : ℤ => h ≠ 0)
           (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) *
             (((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ) : ℝ) : ℂ) *
             ∑ h ∈ Hset,
               SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                 SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                 ∑ r₁ ∈ Ip,
                   ∑ a ∈ (Finset.range L).filter
                       (fun a => (a * r₁) % (d₁ * d₂) = N % (d₁ * d₂) ∧ Nat.Coprime a d₃p),
                     SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)))) =
      ∑ d₂ ∈ S₂, ∑ d₃ ∈ S₂, pairTermV d₂ d₃ := by
    have hper_d1 : ∀ d₁ ∈ D₁_supp,
        ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
          ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
            ((β d₂ * β d₃ : ℝ) : ℂ) *
            (let g := Nat.gcd d₂ d₃
             let d₂p := d₂ / g
             let d₃p := d₃ / g
             let m_L := g * d₂p * d₃p
             let L := d₁ * m_L
             let Hset := (Finset.Icc (-(Hfn m_L : ℤ)) (Hfn m_L : ℤ)).filter (fun h : ℤ => h ≠ 0)
             (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) *
               (((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ) : ℝ) : ℂ) *
               ∑ h ∈ Hset,
                 SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                   SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                   ∑ r₁ ∈ Ip,
                     ∑ a ∈ (Finset.range L).filter
                         (fun a => (a * r₁) % (d₁ * d₂) = N % (d₁ * d₂) ∧ Nat.Coprime a d₃p),
                       SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))) =
        ∑ d₂ ∈ S₂, ∑ d₃ ∈ S₂,
          if (Nat.Coprime d₁ d₂ ∧ Nat.Coprime d₁ d₃) then
            ((β d₂ * β d₃ : ℝ) : ℂ) *
              (((Ip.card : ℝ) / (d₃.totient : ℝ) : ℝ) : ℂ) *
              ((((L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ) : ℝ) : ℂ) *
                ∑ e_φ ∈ E_supp,
                  if e_φ ∣ d₁ then
                    (((1 : ℝ) / (e_φ.totient : ℝ) : ℝ) : ℂ) *
                      ∑ f' ∈ (d₃ / Nat.gcd d₂ d₃).divisors,
                        (ArithmeticFunction.moebius f' : ℂ) * (((d₃ / Nat.gcd d₂ d₃) / f' : ℕ) : ℂ) *
                          ∑ h ∈ (Hset_fn d₂ d₃).filter
                              (fun h => (((d₃ / Nat.gcd d₂ d₃) / f' : ℕ) : ℤ) ∣ h),
                            ∑ r₁ ∈ Ip, d1TermV d₂ d₃ f' h r₁ d₁
                  else 0)
          else 0 := by
      intro d₁ hd₁
      have hd₁_f := Finset.mem_filter.mp hd₁
      have hd₁_I := Finset.mem_Icc.mp hd₁_f.1
      have hphi_d1 : (((1 : ℝ) / (d₁.totient : ℝ) : ℝ) : ℂ) =
          (((1 / (d₁ : ℝ) : ℝ) : ℂ)) *
            ∑ e_φ ∈ E_supp,
              if e_φ ∣ d₁ then (((1 : ℝ) / (e_φ.totient : ℝ) : ℝ) : ℂ) else 0 := by
        have hd1R_ne : (d₁ : ℝ) ≠ 0 := by exact_mod_cast (show d₁ ≠ 0 by omega)
        have hid := div_totient_eq_sum_sqfree_inv_totient d₁ hd₁_I.1
        have hdiv_sub : d₁.divisors.filter Squarefree = E_supp.filter (fun e => e ∣ d₁) := by
          ext e
          simp only [E_supp, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hed, _⟩, hsq⟩
            exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hed hd₁_I.1,
              (Nat.le_of_dvd hd₁_I.1 hed).trans hd₁_I.2⟩, hsq⟩, hed⟩
          · rintro ⟨⟨_, hsq⟩, hed⟩
            exact ⟨⟨hed, by omega⟩, hsq⟩
        rw [hdiv_sub, Finset.sum_filter] at hid
        have hR : (1 : ℝ) / (d₁.totient : ℝ) =
            (1 / (d₁ : ℝ)) * ∑ e_φ ∈ E_supp,
              if e_φ ∣ d₁ then (1 : ℝ) / (e_φ.totient : ℝ) else 0 := by
          rw [← hid]; field_simp [hd1R_ne]
        rw [hR, Complex.ofReal_mul, Complex.ofReal_sum]
        refine congrArg₂ (· * ·) rfl ?_; apply Finset.sum_congr rfl; intro e_φ _; by_cases he : e_φ ∣ d₁ <;> simp [he]
      rw [Finset.sum_filter (s := S₂), Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d₂ hd₂
      by_cases hc12 : Nat.Coprime d₁ d₂
      · rw [ite_eq_left hc12, Finset.sum_filter (s := S₂), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d₃ hd₃
        by_cases hc13 : Nat.Coprime d₁ d₃
        · have hc_both : Nat.Coprime d₁ d₂ ∧ Nat.Coprime d₁ d₃ := ⟨hc12, hc13⟩
          rw [ite_eq_left hc13, ite_eq_left hc_both]
          have hd₂_f := Finset.mem_filter.mp (hS₂_sub hd₂)
          have hd₃_f := Finset.mem_filter.mp (hS₂_sub hd₃)
          have hd₂_I := Finset.mem_Icc.mp hd₂_f.1
          have hd₃_I := Finset.mem_Icc.mp hd₃_f.1
          have hg_pos : 1 ≤ Nat.gcd d₂ d₃ := Nat.gcd_pos_of_pos_left d₃ hd₂_I.1
          have hmL_eq : mL_fn d₂ d₃ = d₂ * (d₃ / Nat.gcd d₂ d₃) := by
            dsimp [mL_fn]; rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ d₃)]
          have hmL_pos : 1 ≤ mL_fn d₂ d₃ := by
            rw [hmL_eq]
            exact Nat.mul_pos hd₂_I.1
              (Nat.div_pos (Nat.le_of_dvd hd₃_I.1 (Nat.gcd_dvd_right _ _)) hg_pos)
          have htot_13 : (((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ) : ℝ) : ℂ) =
              (((Ip.card : ℝ) / (d₃.totient : ℝ) : ℝ) : ℂ) *
                (((1 : ℝ) / (d₁.totient : ℝ) : ℝ) : ℂ) := by
            rw [Nat.totient_mul hc13, Nat.cast_mul, ← Complex.ofReal_mul]
            congr 1; ring
          dsimp only [Hset_fn, mL_fn, d1TermV]
          rw [htot_13, hphi_d1]
          set d₃p := d₃ / Nat.gcd d₂ d₃
          set m_L := Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * d₃p
          set Hset := (Finset.Icc (-(Hfn m_L : ℤ)) (Hfn m_L : ℤ)).filter (fun h : ℤ => h ≠ 0)
          have hinner_hr :
              ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
                (((L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
                (((1 / (d₁ : ℝ) : ℝ) : ℂ)) *
                (∑ h ∈ Hset,
                  SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ)) *
                    SwitchSqrt.eC (-(h : ℝ) * Q₀ / ((d₁ * m_L : ℕ) : ℝ)) *
                    ∑ r₁ ∈ Ip,
                      ∑ a ∈ (Finset.range (d₁ * m_L)).filter
                          (fun a => (a * r₁) % (d₁ * d₂) = N % (d₁ * d₂) ∧ Nat.Coprime a d₃p),
                        SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / ((d₁ * m_L : ℕ) : ℝ))) =
              (((L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
                ∑ f' ∈ d₃p.divisors,
                  (ArithmeticFunction.moebius f' : ℂ) * ((d₃p / f' : ℕ) : ℂ) *
                    ∑ h ∈ Hset.filter (fun h => ((d₃p / f' : ℕ) : ℤ) ∣ h),
                      ∑ r₁ ∈ Ip,
                        (((1 / (d₁ : ℝ) : ℝ) : ℂ) *
                          SwitchSqrt.weightKernel
                            ((h : ℝ) * (L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ))
                            ((h : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * m_L : ℕ) : ℝ))
                            ((d₁ : ℝ) / (D₁ : ℝ)) *
                          SwitchSqrt.eC ((((-(h / (((d₃p / f' : ℕ) : ℤ))) * (N : ℤ) : ℤ) : ℝ) *
                            (zmodInvNat (f' * r₁) (d₂ * d₁) : ℝ)) / ((f' * r₁ : ℕ) : ℝ))) := by
            have hstep_h : ∀ h ∈ Hset,
                ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
                  (((L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
                  (((1 / (d₁ : ℝ) : ℝ) : ℂ)) *
                  (SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ)) *
                    SwitchSqrt.eC (-(h : ℝ) * Q₀ / ((d₁ * m_L : ℕ) : ℝ)) *
                    ∑ r₁ ∈ Ip,
                      ∑ a ∈ (Finset.range (d₁ * m_L)).filter
                          (fun a => (a * r₁) % (d₁ * d₂) = N % (d₁ * d₂) ∧ Nat.Coprime a d₃p),
                        SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / ((d₁ * m_L : ℕ) : ℝ))) =
                (((L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
                  ∑ f' ∈ d₃p.divisors,
                    if (((d₃p / f' : ℕ) : ℤ) ∣ h) then
                      (ArithmeticFunction.moebius f' : ℂ) * ((d₃p / f' : ℕ) : ℂ) *
                        ∑ r₁ ∈ Ip,
                          (((1 / (d₁ : ℝ) : ℝ) : ℂ) *
                            SwitchSqrt.weightKernel
                              ((h : ℝ) * (L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ))
                              ((h : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * m_L : ℕ) : ℝ))
                              ((d₁ : ℝ) / (D₁ : ℝ)) *
                            SwitchSqrt.eC ((((-(h / (((d₃p / f' : ℕ) : ℤ))) * (N : ℤ) : ℤ) : ℝ) *
                              (zmodInvNat (f' * r₁) (d₂ * d₁) : ℝ)) / ((f' * r₁ : ℕ) : ℝ)))
                    else 0 := by
              intro h _
              have hper_r1 : ∀ r₁ ∈ Ip,
                  ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
                    (((L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
                    (((1 / (d₁ : ℝ) : ℝ) : ℂ)) *
                    (SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ)) *
                      SwitchSqrt.eC (-(h : ℝ) * Q₀ / ((d₁ * m_L : ℕ) : ℝ)) *
                      (∑ a ∈ (Finset.range (d₁ * m_L)).filter
                          (fun a => (a * r₁) % (d₁ * d₂) = N % (d₁ * d₂) ∧ Nat.Coprime a d₃p),
                        SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / ((d₁ * m_L : ℕ) : ℝ)))) =
                  (((L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
                    ∑ f' ∈ d₃p.divisors,
                      if (((d₃p / f' : ℕ) : ℤ) ∣ h) then
                        (ArithmeticFunction.moebius f' : ℂ) * ((d₃p / f' : ℕ) : ℂ) *
                          (((1 / (d₁ : ℝ) : ℝ) : ℂ) *
                            SwitchSqrt.weightKernel
                              ((h : ℝ) * (L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ))
                              ((h : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * m_L : ℕ) : ℝ))
                              ((d₁ : ℝ) / (D₁ : ℝ)) *
                            SwitchSqrt.eC ((((-(h / (((d₃p / f' : ℕ) : ℤ))) * (N : ℤ) : ℤ) : ℝ) *
                              (zmodInvNat (f' * r₁) (d₂ * d₁) : ℝ)) / ((f' * r₁ : ℕ) : ℝ)))
                      else 0 := by
                intro r₁ hr₁
                have hr₁_pr : r₁.Prime := (Finset.mem_filter.mp hr₁).2
                have hr₁_gt : R₁ < r₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₁).1).1
                have hr_cop : Nat.Coprime r₁ (d₁ * d₂ * d₃) := by
                  have hc1 : Nat.Coprime r₁ d₁ :=
                    hr₁_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd₁_I.1 (by omega))
                  have hc2 : Nat.Coprime r₁ d₂ :=
                    hr₁_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd₂_I.1 (by omega))
                  have hc3 : Nat.Coprime r₁ d₃ :=
                    hr₁_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd₃_I.1 (by omega))
                  exact (hc1.mul_right hc2).mul_right hc3
                have hrec := chatV_mobius_reciprocity (N := N) h hd₁_I.1 hd₂_I.1 hd₃_I.1 hr₁_pr.one_le
                  hc12 hc13 hd₂_f.2.2.1 hd₃_f.2.2.1 hr_cop
                dsimp only at hrec
                rw [hrec]
                have hwk_eq := bump_to_weightKernel_eq (D₁ := D₁) (d₁ := d₁) (m_L := m_L)
                  (L_Q := L_Q) (r₁ := r₁) (N := N) (Q₀ := Q₀) h hD₁_1 hd₁_I.1 hmL_pos hr₁_pr.one_le
                dsimp only at hwk_eq
                let f_sum := ∑ f' ∈ d₃p.divisors,
                  if (((d₃p / f' : ℕ) : ℤ) ∣ h) then
                    (ArithmeticFunction.moebius f' : ℂ) * ((d₃p / f' : ℕ) : ℂ) *
                      SwitchSqrt.eC ((((-(h / (((d₃p / f' : ℕ) : ℤ))) * (N : ℤ) : ℤ) : ℝ) *
                        (zmodInvNat (f' * r₁) (d₂ * d₁) : ℝ)) / ((f' * r₁ : ℕ) : ℝ))
                  else 0
                change ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
                    (((L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
                    (((1 / (d₁ : ℝ) : ℝ) : ℂ)) *
                    (SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ)) *
                      SwitchSqrt.eC (-(h : ℝ) * Q₀ / ((d₁ * m_L : ℕ) : ℝ)) *
                      (SwitchSqrt.eC (((h : ℝ) * (N : ℝ)) / (((d₁ * m_L : ℕ) : ℝ) * (r₁ : ℝ))) * f_sum)) = _
                have hrearrange :
                    ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
                      (((L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
                      (((1 / (d₁ : ℝ) : ℝ) : ℂ)) *
                      (SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ)) *
                        SwitchSqrt.eC (-(h : ℝ) * Q₀ / ((d₁ * m_L : ℕ) : ℝ)) *
                        (SwitchSqrt.eC (((h : ℝ) * (N : ℝ)) / (((d₁ * m_L : ℕ) : ℝ) * (r₁ : ℝ))) * f_sum)) =
                    (((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
                      (((L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
                      SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ)) *
                      SwitchSqrt.eC (-(h : ℝ) * Q₀ / ((d₁ * m_L : ℕ) : ℝ)) *
                      SwitchSqrt.eC (((h : ℝ) * (N : ℝ)) / (((d₁ * m_L : ℕ) : ℝ) * (r₁ : ℝ)))) *
                    ((((1 / (d₁ : ℝ) : ℝ) : ℂ)) * f_sum) := by ring
                rw [hrearrange, hwk_eq, mul_assoc]
                refine congrArg₂ (· * ·) rfl ?_
                dsimp only [f_sum]
                rw [Finset.mul_sum, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro f' _
                by_cases hdvd_f : ((d₃p / f' : ℕ) : ℤ) ∣ h
                · rw [ite_eq_left hdvd_f, ite_eq_left hdvd_f]; ring
                · rw [ite_eq_right hdvd_f, ite_eq_right hdvd_f]; simp
              rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_congr rfl hper_r1,
                ← Finset.mul_sum, Finset.sum_comm]
              refine congrArg₂ (· * ·) rfl ?_
              apply Finset.sum_congr rfl; intro f' _
              by_cases hdvd_f : ((d₃p / f' : ℕ) : ℤ) ∣ h
              · rw [Finset.sum_congr rfl (fun r₁ _ => ite_eq_left hdvd_f), ← Finset.mul_sum,
                  ite_eq_left hdvd_f]
              · rw [ite_eq_right hdvd_f]
                apply Finset.sum_eq_zero; intro r₁ _; rw [ite_eq_right hdvd_f]
            rw [Finset.mul_sum, Finset.sum_congr rfl hstep_h, ← Finset.mul_sum, Finset.sum_comm]
            refine congrArg₂ (· * ·) rfl ?_
            apply Finset.sum_congr rfl; intro f' _
            symm
            rw [Finset.sum_filter, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro h _
            by_cases hdvd_f : ((d₃p / f' : ℕ) : ℤ) ∣ h
            · rw [ite_eq_left hdvd_f, ite_eq_left hdvd_f]
            · rw [ite_eq_right hdvd_f, ite_eq_right hdvd_f, mul_zero]
          set S_f' : ℂ := ∑ f' ∈ d₃p.divisors,
            (ArithmeticFunction.moebius f' : ℂ) * ((d₃p / f' : ℕ) : ℂ) *
              ∑ h ∈ Hset.filter (fun h => ((d₃p / f' : ℕ) : ℤ) ∣ h),
                ∑ r₁ ∈ Ip,
                  (((1 / (d₁ : ℝ) : ℝ) : ℂ) *
                    SwitchSqrt.weightKernel
                      ((h : ℝ) * (L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ))
                      ((h : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * m_L : ℕ) : ℝ))
                      ((d₁ : ℝ) / (D₁ : ℝ)) *
                    SwitchSqrt.eC ((((-(h / (((d₃p / f' : ℕ) : ℤ))) * (N : ℤ) : ℤ) : ℝ) *
                      (zmodInvNat (f' * r₁) (d₂ * d₁) : ℝ)) / ((f' * r₁ : ℕ) : ℝ)))
          set S_hr : ℂ := ∑ h ∈ Hset,
            SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ)) *
              SwitchSqrt.eC (-(h : ℝ) * Q₀ / ((d₁ * m_L : ℕ) : ℝ)) *
              ∑ r₁ ∈ Ip,
                ∑ a ∈ (Finset.range (d₁ * m_L)).filter
                    (fun a => (a * r₁) % (d₁ * d₂) = N % (d₁ * d₂) ∧ Nat.Coprime a d₃p),
                  SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / ((d₁ * m_L : ℕ) : ℝ))
          calc ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
                (((β d₂ * β d₃ : ℝ) : ℂ) *
                  ((((L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
                    ((((Ip.card : ℝ) / (d₃.totient : ℝ) : ℝ) : ℂ) *
                      ((((1 / (d₁ : ℝ) : ℝ) : ℂ)) *
                        ∑ e_φ ∈ E_supp,
                          if e_φ ∣ d₁ then (((1 : ℝ) / (e_φ.totient : ℝ) : ℝ) : ℂ) else 0)) *
                    S_hr))
              = ((β d₂ * β d₃ : ℝ) : ℂ) *
                (((Ip.card : ℝ) / (d₃.totient : ℝ) : ℝ) : ℂ) *
                ((∑ e_φ ∈ E_supp,
                    if e_φ ∣ d₁ then (((1 : ℝ) / (e_φ.totient : ℝ) : ℝ) : ℂ) else 0) *
                  (((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
                    (((L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
                    (((1 / (d₁ : ℝ) : ℝ) : ℂ)) * S_hr)) := by ring
            _ = ((β d₂ * β d₃ : ℝ) : ℂ) *
                (((Ip.card : ℝ) / (d₃.totient : ℝ) : ℝ) : ℂ) *
                ((∑ e_φ ∈ E_supp,
                    if e_φ ∣ d₁ then (((1 : ℝ) / (e_φ.totient : ℝ) : ℝ) : ℂ) else 0) *
                  ((((L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) * S_f')) := by
                rw [hinner_hr]
            _ = ((β d₂ * β d₃ : ℝ) : ℂ) *
                (((Ip.card : ℝ) / (d₃.totient : ℝ) : ℝ) : ℂ) *
                ((((L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
                  ∑ e_φ ∈ E_supp,
                    if e_φ ∣ d₁ then (((1 : ℝ) / (e_φ.totient : ℝ) : ℝ) : ℂ) * S_f' else 0) := by
                have hdist :
                    (∑ e_φ ∈ E_supp,
                      if e_φ ∣ d₁ then (((1 : ℝ) / (e_φ.totient : ℝ) : ℝ) : ℂ) else 0) * S_f' =
                    ∑ e_φ ∈ E_supp,
                      if e_φ ∣ d₁ then (((1 : ℝ) / (e_φ.totient : ℝ) : ℝ) : ℂ) * S_f' else 0 := by
                  rw [Finset.sum_mul]
                  apply Finset.sum_congr rfl; intro e_φ _; by_cases he : e_φ ∣ d₁ <;> simp [he]
                rw [← mul_assoc ((∑ e_φ ∈ E_supp, _)),
                  mul_comm (∑ e_φ ∈ E_supp, _) (((L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ),
                  mul_assoc (((L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ), hdist]
        · have hc_not : ¬ (Nat.Coprime d₁ d₂ ∧ Nat.Coprime d₁ d₃) := fun h => hc13 h.2
          rw [ite_eq_right hc13, ite_eq_right hc_not, mul_zero]
      · rw [ite_eq_right hc12, mul_zero]
        symm
        apply Finset.sum_eq_zero; intro d₃ _
        have hc_not : ¬ (Nat.Coprime d₁ d₂ ∧ Nat.Coprime d₁ d₃) := fun h => hc12 h.1
        rw [ite_eq_right hc_not]
    rw [Finset.sum_congr rfl hper_d1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d₂ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d₃ _
    rw [← Finset.sum_filter]
    dsimp [pairTermV]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl ?_)
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e_φ _
    rw [← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_comm]
    refine congrArg₂ (· * ·) rfl ?_
    apply Finset.sum_congr rfl; intro f' hf'_mem
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine congrArg₂ (· * ·) rfl ?_
    apply Finset.sum_congr rfl; intro h _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r₁ _
    apply Finset.sum_congr _ (fun _ _ => rfl)
    have hf'_dvd_3p : f' ∣ (d₃ / Nat.gcd d₂ d₃) := (Nat.mem_divisors.mp hf'_mem).1
    have h3p_dvd_3 : (d₃ / Nat.gcd d₂ d₃) ∣ d₃ :=
      ⟨Nat.gcd d₂ d₃, (Nat.mul_div_cancel' (Nat.gcd_dvd_right d₂ d₃)).symm.trans (mul_comm _ _)⟩
    have hf'_dvd_3 : f' ∣ d₃ := hf'_dvd_3p.trans h3p_dvd_3
    ext d₁
    simp only [D₁_supp, D1_filtV, Finset.mem_filter, Nat.coprime_mul_iff_right]
    constructor
    · rintro ⟨⟨⟨hI, hodd, hcN⟩, hc2, hc3⟩, heφ⟩
      exact ⟨hI, hodd, Nat.Coprime.coprime_dvd_right hf'_dvd_3 hc3, ⟨⟨hcN, hc2⟩, hc3⟩, heφ⟩
    · rintro ⟨hI, hodd, _, ⟨⟨hcN, hc2⟩, hc3⟩, heφ⟩
      exact ⟨⟨⟨hI, hodd, hcN⟩, hc2, hc3⟩, heφ⟩
  rw [hswap]
  have hBR₂_ge1 : (1 : ℝ) ≤ ((B * R₂ : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hB (show 1 ≤ R₂ by omega)
  have hlogBR2_nn : 0 ≤ Real.log ((B * R₂ : ℕ) : ℝ) := Real.log_nonneg hBR₂_ge1
  have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  have hlog3D_nn : 0 ≤ Real.log ((3 * D₁ : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * D₁ by omega))
  have hsum_eφ :
      (∑ e_φ ∈ E_supp, (1 : ℝ) / (e_φ.totient : ℝ)) ≤
      3 * (1 + Real.log ((3 * D₁ : ℕ) : ℝ)) := by
    have hsub : E_supp ⊆ Finset.Icc 1 (3 * D₁) := Finset.filter_subset _ _
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc (∑ e_φ ∈ E_supp, (1 : ℝ) / (e_φ.totient : ℝ))
        ≤ ∑ e_φ ∈ Finset.Icc 1 (3 * D₁), (1 : ℝ) / (e_φ.totient : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ Real.exp 1 * (1 + Real.log ((3 * D₁ : ℕ) : ℝ)) :=
          ExceptionalModuli.sum_inv_totient_le (3 * D₁) (by omega)
      _ ≤ 3 * (1 + Real.log ((3 * D₁ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right he1 (by positivity)
  set K_V : ℝ := 7056 * C_sm * M_β ^ 2 * M_τ1 ^ 3 * X_scale ^ 3 * W_osc ^ 2 *
    (((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ)) *
    (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
    (1 + Real.log (B : ℝ)) *
    (1 + Real.log ((3 * D₁ : ℕ) : ℝ)) *
    (2 * Real.log ((B * R₂ : ℕ) : ℝ) + 6)
  have hKV_nn : 0 ≤ K_V := by dsimp [K_V]; positivity
  have hper_d23 : ∀ d₂ ∈ S₂, ∀ d₃ ∈ S₂, ‖pairTermV d₂ d₃‖ ≤ K_V := by
    intro d₂ hd₂ d₃ hd₃
    have hd₂_f := Finset.mem_filter.mp (hS₂_sub hd₂)
    have hd₃_f := Finset.mem_filter.mp (hS₂_sub hd₃)
    have hd₂_I := Finset.mem_Icc.mp hd₂_f.1
    have hd₃_I := Finset.mem_Icc.mp hd₃_f.1
    set g := Nat.gcd d₂ d₃
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left d₃ hd₂_I.1
    set d₃p := d₃ / g
    have hd3_eq : g * d₃p = d₃ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₂ d₃)
    have hd3p_pos : 1 ≤ d₃p := Nat.div_pos (Nat.le_of_dvd hd₃_I.1 (Nat.gcd_dvd_right d₂ d₃)) hg_pos
    have hd3p_dvd_3 : d₃p ∣ d₃ := ⟨g, hd3_eq.symm.trans (mul_comm _ _)⟩
    have hcop_23 : Nat.Coprime (d₂ / g) d₃p := Nat.coprime_div_gcd_div_gcd hg_pos
    have hcop_g3 : Nat.Coprime g d₃p := (Nat.squarefree_mul_iff.mp (hd3_eq.symm ▸ hd₃_f.2.2.1)).1
    have hcop_d2_3p : Nat.Coprime d₂ d₃p := by
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ d₃)]; exact hcop_g3.mul_left hcop_23
    have hmL_eq : mL_fn d₂ d₃ = d₂ * d₃p := by
      dsimp [mL_fn, g, d₃p]; rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ d₃)]
    have hmL_pos : 1 ≤ mL_fn d₂ d₃ := by rw [hmL_eq]; exact Nat.mul_pos hd₂_I.1 hd3p_pos
    have hmL_le : mL_fn d₂ d₃ ≤ B ^ 2 := by
      rw [hmL_eq, sq]; exact Nat.mul_le_mul hd₂_I.2 ((Nat.div_le_self _ _).trans hd₃_I.2)
    have hH_prop := hH_bd (mL_fn d₂ d₃) (Finset.mem_Icc.mpr ⟨hmL_pos, hmL_le⟩)
    set H := Hfn (mL_fn d₂ d₃)
    have hMcop_pos : 1 ≤ N * d₂ * d₃ := Nat.mul_pos (Nat.mul_pos hN hd₂_I.1) hd₃_I.1
    have hMcop_mem : N * d₂ * d₃ ∈ Finset.Icc 1 (N * B ^ 2) := by
      refine Finset.mem_Icc.mpr ⟨hMcop_pos, ?_⟩
      calc N * d₂ * d₃ = N * (d₂ * d₃) := by ring
        _ ≤ N * (B * B) := Nat.mul_le_mul_left N (Nat.mul_le_mul hd₂_I.2 hd₃_I.2)
        _ = N * B ^ 2 := by ring
    have hτ_Mcop : (((N * d₂ * d₃).divisors.card : ℕ) : ℝ) ≤ M_τ1 := hτ1_bd _ hMcop_mem
    have hτ_d3 : ((d₃.divisors.card : ℕ) : ℝ) ≤ M_τ1 := by
      refine hτ1_bd d₃ (Finset.mem_Icc.mpr ⟨hd₃_I.1, ?_⟩)
      calc d₃ ≤ B := hd₃_I.2
        _ ≤ 1 * (B * 1) := by omega
        _ ≤ N * B ^ 2 := by rw [sq]; exact Nat.mul_le_mul hN (Nat.mul_le_mul_left B hB)
    set B_r_base : ℝ := 196 * C_sm * M_τ1 ^ 2 * X_scale ^ 2 * W_osc ^ 2 *
      ((d₃ : ℝ) / (D₁ : ℝ)) *
      (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
      (2 * Real.log ((B * R₂ : ℕ) : ℝ) + 6)
    have hBr_nn : 0 ≤ B_r_base := by dsimp [B_r_base]; positivity
    let fTermV (e_φ f' : ℕ) : ℂ :=
      (ArithmeticFunction.moebius f' : ℂ) * ((d₃p / f' : ℕ) : ℂ) *
        ∑ h ∈ (Hset_fn d₂ d₃).filter (fun h => ((d₃p / f' : ℕ) : ℤ) ∣ h),
          ∑ r₁ ∈ Ip, ∑ d₁ ∈ D1_filtV d₂ d₃ e_φ f', d1TermV d₂ d₃ f' h r₁ d₁
    have hper_f' : ∀ e_φ ∈ E_supp, ∀ f' ∈ d₃p.divisors,
        ‖fTermV e_φ f'‖ ≤ (2 * (H : ℝ)) * B_r_base := by
      intro e_φ he_φ f' hf'_mem
      have heφ_pos : 1 ≤ e_φ := (Finset.mem_Icc.mp (Finset.mem_filter.mp he_φ).1).1
      have hf'_dvd_3p : f' ∣ d₃p := (Nat.mem_divisors.mp hf'_mem).1
      have hf'_dvd_3 : f' ∣ d₃ := hf'_dvd_3p.trans hd3p_dvd_3
      have hf'_pos : 1 ≤ f' := Nat.pos_of_dvd_of_pos hf'_dvd_3 hd₃_I.1
      have hf'_le_3 : f' ≤ d₃ := Nat.le_of_dvd hd₃_I.1 hf'_dvd_3
      have hf'_odd : Odd f' := by
        obtain ⟨k, hk⟩ := hf'_dvd_3
        exact (Nat.odd_mul.mp (hk ▸ hd₃_f.2.1)).1
      have hf'_sq : Squarefree f' := hd₃_f.2.2.1.squarefree_of_dvd hf'_dvd_3
      have hcop_d2_f' : Nat.Coprime d₂ f' :=
        Nat.Coprime.coprime_dvd_right hf'_dvd_3p hcop_d2_3p
      set f := d₃p / f'
      have hf_pos : 1 ≤ f := Nat.div_pos (Nat.le_of_dvd hd3p_pos hf'_dvd_3p) hf'_pos
      have hper_h : ∀ h ∈ (Hset_fn d₂ d₃).filter (fun h => (f : ℤ) ∣ h),
          ‖∑ r₁ ∈ Ip, ∑ d₁ ∈ D1_filtV d₂ d₃ e_φ f', d1TermV d₂ d₃ f' h r₁ d₁‖ ≤ B_r_base := by
        intro h hh_f
        have hh := (Finset.mem_filter.mp hh_f).1
        have hdvd_fh : (f : ℤ) ∣ h := (Finset.mem_filter.mp hh_f).2
        have hh_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
        have hh_ne : h ≠ 0 := (Finset.mem_filter.mp hh).2
        have hh_abs_le : h.natAbs ≤ H := by omega
        have hh_scale : (h.natAbs : ℝ) ≤
            (3 * (D₁ : ℝ) * (mL_fn d₂ d₃ : ℝ) / (L_Q : ℝ)) * X_scale :=
          (by exact_mod_cast hh_abs_le : (h.natAbs : ℝ) ≤ (H : ℝ)).trans hH_prop.1
        set h' : ℤ := h / (f : ℤ)
        have hh_eq : h = (f : ℤ) * h' := (Int.mul_ediv_cancel' hdvd_fh).symm
        have hh'_ne : h' ≠ 0 := by intro h0; rw [h0, mul_zero] at hh_eq; exact hh_ne hh_eq
        have hh'_abs_le : h'.natAbs ≤ H := by
          have : h.natAbs = f * h'.natAbs := by
            rw [hh_eq, Int.natAbs_mul, Int.natAbs_natCast]
          calc h'.natAbs ≤ f * h'.natAbs := Nat.le_mul_of_pos_left _ hf_pos
            _ = h.natAbs := this.symm
            _ ≤ H := hh_abs_le
        let F_r1 (r₁ : ℕ) : ℝ :=
          Real.sqrt ((Nat.gcd ((-h' * (N : ℤ)).natAbs) r₁ : ℝ) * (r₁ : ℝ))
        set C_rV : ℝ := 98 * C_sm * M_τ1 ^ 2 * X_scale ^ 2 * W_osc ^ 2 *
          ((d₃ : ℝ) / (D₁ : ℝ)) * (2 * Real.log ((B * R₂ : ℕ) : ℝ) + 6)
        have hper_r1 : ∀ r₁ ∈ Ip,
            ‖∑ d₁ ∈ D1_filtV d₂ d₃ e_φ f', d1TermV d₂ d₃ f' h r₁ d₁‖ ≤ C_rV * F_r1 r₁ := by
          intro r₁ hr₁
          have hr₁_pr : r₁.Prime := (Finset.mem_filter.mp hr₁).2
          have hr₁_I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₁).1
          have hd2_r1 : Nat.Coprime d₂ r₁ :=
            (hr₁_pr.coprime_iff_not_dvd.mpr
              (Nat.not_dvd_of_pos_of_lt hd₂_I.1 (by omega))).symm
          have hsm_r1 := hsm D₁ (N * d₂ * d₃) e_φ f' r₁ d₂ true
            (-h' * (N : ℤ))
            ((h : ℝ) * (L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ))
            ((h : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ))
            hD₁ hMcop_pos heφ_pos hf'_pos hf'_odd hf'_sq hr₁_pr
            (by omega) (by omega) (hcop_d2_f'.mul_right hd2_r1)
          have hcongr_d1 :
              (∑ d₁ ∈ D1_filtV d₂ d₃ e_φ f', d1TermV d₂ d₃ f' h r₁ d₁) =
              ∑ d₁ ∈ D1_filtV d₂ d₃ e_φ f',
                (if true then ((1 / (d₁ : ℝ) : ℝ) : ℂ) else 1) *
                  SwitchSqrt.weightKernel
                    ((h : ℝ) * (L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ))
                    ((h : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ))
                    ((d₁ : ℝ) / (D₁ : ℝ)) *
                  SwitchSqrt.eC ((((-h' * (N : ℤ) : ℤ) : ℝ) *
                    (zmodInvNat (f' * r₁) (d₂ * d₁) : ℝ)) / ((f' * r₁ : ℕ) : ℝ)) := by
            apply Finset.sum_congr rfl; intro d₁ _; simp [d1TermV, h', f, d₃p, g]
          rw [hcongr_d1]
          refine hsm_r1.trans ?_
          simp only [↓reduceIte]
          have hosc49 := one_add_abs_alpha_beta_sq_le hD₁_1 hmL_pos hLQ_1 hX hWosc
            hh_scale (hQ0_bd r₁ hr₁)
          have hdiv_fr1 : (((f' * r₁).divisors.card : ℕ) : ℝ) ≤ 2 * M_τ1 := by
            have h1 : (f' * r₁).divisors.card ≤ f'.divisors.card * r₁.divisors.card :=
              ExceptionalModuli.divisors_card_mul_le f' r₁
            have h2 : r₁.divisors.card = 2 := by
              rw [hr₁_pr.divisors, Finset.card_pair hr₁_pr.ne_one.symm]
            have h3 : f'.divisors.card ≤ d₃.divisors.card :=
              ExceptionalModuli.divisors_card_le_of_dvd hf'_dvd_3 (by omega)
            have h4 : (((f' * r₁).divisors.card : ℕ) : ℝ) ≤ 2 * ((d₃.divisors.card : ℕ) : ℝ) := by
              rw [h2] at h1
              have : (f' * r₁).divisors.card ≤ 2 * d₃.divisors.card := by omega
              exact_mod_cast this
            linarith
          have hcop_f'_r1 : Nat.Coprime f' r₁ :=
            (hr₁_pr.coprime_iff_not_dvd.mpr
              (Nat.not_dvd_of_pos_of_lt hf'_pos (by omega))).symm
          have hsqrt_fr1 :
              Real.sqrt ((Nat.gcd ((-h' * (N : ℤ)).natAbs) (f' * r₁) : ℝ) * ((f' * r₁ : ℕ) : ℝ)) ≤
              (d₃ : ℝ) * F_r1 r₁ := by
            have hgcd_mul : Nat.gcd ((-h' * (N : ℤ)).natAbs) (f' * r₁) ≤
                f' * Nat.gcd ((-h' * (N : ℤ)).natAbs) r₁ := by
              refine Nat.le_of_dvd (Nat.mul_pos hf'_pos (Nat.gcd_pos_of_pos_right _ hr₁_pr.pos)) ?_
              rw [← Nat.gcd_mul_left]
              exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_mul_left _ f'))
                (Nat.gcd_dvd_right _ _)
            have hprod_le :
                (Nat.gcd ((-h' * (N : ℤ)).natAbs) (f' * r₁) : ℝ) * ((f' * r₁ : ℕ) : ℝ) ≤
                ((d₃ : ℝ) * (d₃ : ℝ)) *
                  ((Nat.gcd ((-h' * (N : ℤ)).natAbs) r₁ : ℝ) * (r₁ : ℝ)) := by
              have hf'3_R : (f' : ℝ) ≤ (d₃ : ℝ) := by exact_mod_cast hf'_le_3
              calc (Nat.gcd ((-h' * (N : ℤ)).natAbs) (f' * r₁) : ℝ) * ((f' * r₁ : ℕ) : ℝ)
                  ≤ ((f' : ℝ) * (Nat.gcd ((-h' * (N : ℤ)).natAbs) r₁ : ℝ)) *
                      ((f' : ℝ) * (r₁ : ℝ)) := by
                    push_cast
                    apply mul_le_mul_of_nonneg_right
                    · exact_mod_cast hgcd_mul
                    · positivity
                _ = ((f' : ℝ) * (f' : ℝ)) *
                      ((Nat.gcd ((-h' * (N : ℤ)).natAbs) r₁ : ℝ) * (r₁ : ℝ)) := by ring
                _ ≤ ((d₃ : ℝ) * (d₃ : ℝ)) *
                      ((Nat.gcd ((-h' * (N : ℤ)).natAbs) r₁ : ℝ) * (r₁ : ℝ)) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul hf'3_R hf'3_R (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                      (by positivity)
            calc Real.sqrt ((Nat.gcd ((-h' * (N : ℤ)).natAbs) (f' * r₁) : ℝ) * ((f' * r₁ : ℕ) : ℝ))
                ≤ Real.sqrt (((d₃ : ℝ) ^ 2) *
                    ((Nat.gcd ((-h' * (N : ℤ)).natAbs) r₁ : ℝ) * (r₁ : ℝ))) :=
                  Real.sqrt_le_sqrt (by simpa [sq] using hprod_le)
              _ = (d₃ : ℝ) * F_r1 r₁ := by
                  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
          have hlog_fr1 : 2 * Real.log ((f' * r₁ : ℕ) : ℝ) + 6 ≤
              2 * Real.log ((B * R₂ : ℕ) : ℝ) + 6 := by
            have hle_BR : f' * r₁ ≤ B * R₂ :=
              Nat.mul_le_mul (hf'_le_3.trans hd₃_I.2) hr₁_I.2
            have : Real.log ((f' * r₁ : ℕ) : ℝ) ≤ Real.log ((B * R₂ : ℕ) : ℝ) :=
              Real.log_le_log (by exact_mod_cast Nat.mul_pos hf'_pos hr₁_pr.pos)
                (by exact_mod_cast hle_BR)
            linarith
          have hleft :
              C_sm * (1 / (D₁ : ℝ)) * (((N * d₂ * d₃).divisors.card : ℕ) : ℝ) *
                (1 + |(h : ℝ) * (L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ)| +
                  |(h : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ)|) ^ 2 ≤
              C_sm * (1 / (D₁ : ℝ)) * M_τ1 * (49 * X_scale ^ 2 * W_osc ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hτ_Mcop (by positivity))
              hosc49 (by positivity) (by positivity)
          have hright :
              (((f' * r₁).divisors.card : ℕ) : ℝ) *
                Real.sqrt ((Nat.gcd ((-h' * (N : ℤ)).natAbs) (f' * r₁) : ℝ) * ((f' * r₁ : ℕ) : ℝ)) *
                (2 * Real.log ((f' * r₁ : ℕ) : ℝ) + 6) ≤
              (2 * M_τ1) * ((d₃ : ℝ) * F_r1 r₁) * (2 * Real.log ((B * R₂ : ℕ) : ℝ) + 6) := by
            apply mul_le_mul
              (mul_le_mul hdiv_fr1 hsqrt_fr1 (Real.sqrt_nonneg _) (by positivity))
              hlog_fr1
            · have : 0 ≤ Real.log ((f' * r₁ : ℕ) : ℝ) :=
                Real.log_nonneg (by exact_mod_cast Nat.mul_pos hf'_pos hr₁_pr.pos)
              positivity
            · exact mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
          have hr_nn : 0 ≤ (((f' * r₁).divisors.card : ℕ) : ℝ) *
              Real.sqrt ((Nat.gcd ((-h' * (N : ℤ)).natAbs) (f' * r₁) : ℝ) * ((f' * r₁ : ℕ) : ℝ)) *
              (2 * Real.log ((f' * r₁ : ℕ) : ℝ) + 6) := by
            have : 0 ≤ Real.log ((f' * r₁ : ℕ) : ℝ) :=
              Real.log_nonneg (by exact_mod_cast Nat.mul_pos hf'_pos hr₁_pr.pos)
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (by linarith)
          calc C_sm * (1 / (D₁ : ℝ)) * (((N * d₂ * d₃).divisors.card : ℕ) : ℝ) *
                (1 + |(h : ℝ) * (L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ)| +
                  |(h : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ)|) ^ 2 *
                ((((f' * r₁).divisors.card : ℕ) : ℝ) *
                  Real.sqrt ((Nat.gcd ((-h' * (N : ℤ)).natAbs) (f' * r₁) : ℝ) * ((f' * r₁ : ℕ) : ℝ)) *
                  (2 * Real.log ((f' * r₁ : ℕ) : ℝ) + 6))
              ≤ (C_sm * (1 / (D₁ : ℝ)) * M_τ1 * (49 * X_scale ^ 2 * W_osc ^ 2)) *
                  ((2 * M_τ1) * ((d₃ : ℝ) * F_r1 r₁) * (2 * Real.log ((B * R₂ : ℕ) : ℝ) + 6)) :=
                mul_le_mul hleft hright hr_nn (by positivity)
            _ = C_rV * F_r1 r₁ := by dsimp [C_rV]; ring
        have hsum_Fr1 : ∑ r₁ ∈ Ip, F_r1 r₁ ≤
            2 * (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) := by
          refine sum_Ip_sqrt_gcd_le hN hcube hR F_r1 ?_ ?_
          · intro r₁ hr₁ hndvd
            have hr₁_pr : r₁.Prime := (Finset.mem_filter.mp hr₁).2
            have hr₁_I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₁).1
            dsimp [F_r1]
            have hh'_cop : Nat.Coprime h'.natAbs r₁ :=
              (hr₁_pr.coprime_iff_not_dvd.mpr
                (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hh'_ne)
                  (lt_of_le_of_lt hh'_abs_le (lt_trans hH_prop.2 hr₁_I.1)))).symm
            have hN_cop : Nat.Coprime N r₁ := (hr₁_pr.coprime_iff_not_dvd.mpr hndvd).symm
            have hA_abs : (-h' * (N : ℤ)).natAbs = h'.natAbs * N := by
              rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
            rw [hA_abs, (hh'_cop.mul_left hN_cop).gcd_eq_one, Nat.cast_one, one_mul]
            exact Real.sqrt_le_sqrt (by exact_mod_cast hr₁_I.2)
          · intro r₁ hr₁ _
            have hr₁_pr : r₁.Prime := (Finset.mem_filter.mp hr₁).2
            have hr₁_I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₁).1
            dsimp [F_r1]
            have hgcd_le : Nat.gcd ((-h' * (N : ℤ)).natAbs) r₁ ≤ r₁ :=
              Nat.le_of_dvd hr₁_pr.pos (Nat.gcd_dvd_right _ _)
            calc Real.sqrt ((Nat.gcd ((-h' * (N : ℤ)).natAbs) r₁ : ℝ) * (r₁ : ℝ))
                ≤ Real.sqrt ((R₂ : ℝ) * (R₂ : ℝ)) :=
                  Real.sqrt_le_sqrt (mul_le_mul (by exact_mod_cast (hgcd_le.trans hr₁_I.2))
                    (by exact_mod_cast hr₁_I.2) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              _ = (R₂ : ℝ) := Real.sqrt_mul_self (Nat.cast_nonneg _)
        calc ‖∑ r₁ ∈ Ip, ∑ d₁ ∈ D1_filtV d₂ d₃ e_φ f', d1TermV d₂ d₃ f' h r₁ d₁‖
            ≤ ∑ r₁ ∈ Ip, C_rV * F_r1 r₁ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum hper_r1)
          _ = C_rV * ∑ r₁ ∈ Ip, F_r1 r₁ := by rw [← Finset.mul_sum]
          _ ≤ C_rV * (2 * (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ))) :=
              mul_le_mul_of_nonneg_left hsum_Fr1 (by dsimp [C_rV]; positivity)
          _ = B_r_base := by dsimp [B_r_base, C_rV]; ring
      have hcard_mult : f * ((Hset_fn d₂ d₃).filter (fun h => (f : ℤ) ∣ h)).card ≤ 2 * H := by
        set M_hf : ℕ := H / f
        let Hdiv := (Finset.Icc (-(M_hf : ℤ)) (M_hf : ℤ)).filter (fun k : ℤ => k ≠ 0)
        have hinj : ((Hset_fn d₂ d₃).filter (fun h => (f : ℤ) ∣ h)).card ≤ Hdiv.card := by
          refine Finset.card_le_card_of_injOn (fun h => h / (f : ℤ)) ?_ ?_
          · intro h hh_f
            dsimp only
            have hh_m := Finset.mem_filter.mp (Finset.mem_filter.mp hh_f).1
            have hdvd_fh : (f : ℤ) ∣ h := (Finset.mem_filter.mp hh_f).2
            have heq := (Int.mul_ediv_cancel' hdvd_fh).symm
            have hne : h / (f : ℤ) ≠ 0 := by
              intro h0; rw [h0, mul_zero] at heq; exact hh_m.2 heq
            have habs : (h / (f : ℤ)).natAbs ≤ M_hf := by
              dsimp only [M_hf]
              refine (Nat.le_div_iff_mul_le hf_pos).mpr ?_
              have : h.natAbs = (h / (f : ℤ)).natAbs * f := by
                conv_lhs => rw [heq]
                rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
              have hle : h.natAbs ≤ H := by
                have := Finset.mem_Icc.mp hh_m.1; omega
              omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, hne⟩
            rcases Int.natAbs_eq (h / (f : ℤ)) with hq | hq <;> omega
          · intro h₁ hh₁ h₂ hh₂ heq
            dsimp only at heq
            have hd₁ := (Finset.mem_filter.mp hh₁).2
            have hd₂ := (Finset.mem_filter.mp hh₂).2
            rw [← Int.mul_ediv_cancel' hd₁, ← Int.mul_ediv_cancel' hd₂, heq]
        have hcard_Hdiv : Hdiv.card ≤ 2 * M_hf := by
          have hnn : (0 : ℤ) ≤ (M_hf : ℤ) := Nat.cast_nonneg M_hf
          have h0m : (0 : ℤ) ∈ Finset.Icc (-(M_hf : ℤ)) (M_hf : ℤ) :=
            Finset.mem_Icc.mpr ⟨neg_nonpos.mpr hnn, hnn⟩
          have heq : Hdiv = (Finset.Icc (-(M_hf : ℤ)) (M_hf : ℤ)).erase 0 := by
            ext x; simp [Hdiv, and_comm]
          rw [heq, Finset.card_erase_of_mem h0m]
          simp only [Int.card_Icc]; omega
        calc f * ((Hset_fn d₂ d₃).filter (fun h => (f : ℤ) ∣ h)).card
            ≤ f * Hdiv.card := Nat.mul_le_mul_left f hinj
          _ ≤ f * (2 * (H / f)) := Nat.mul_le_mul_left f hcard_Hdiv
          _ = 2 * (f * (H / f)) := by ring
          _ ≤ 2 * H := Nat.mul_le_mul_left 2 (Nat.mul_div_le H f)
      dsimp [fTermV]
      change ‖(ArithmeticFunction.moebius f' : ℂ) * (f : ℂ) *
        ∑ h ∈ (Hset_fn d₂ d₃).filter (fun h => (f : ℤ) ∣ h),
          ∑ r₁ ∈ Ip, ∑ d₁ ∈ D1_filtV d₂ d₃ e_φ f', d1TermV d₂ d₃ f' h r₁ d₁‖ ≤ _
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have hsum_h :
          ‖∑ h ∈ (Hset_fn d₂ d₃).filter (fun h => (f : ℤ) ∣ h),
            ∑ r₁ ∈ Ip, ∑ d₁ ∈ D1_filtV d₂ d₃ e_φ f', d1TermV d₂ d₃ f' h r₁ d₁‖ ≤
          (((Hset_fn d₂ d₃).filter (fun h => (f : ℤ) ∣ h)).card : ℝ) * B_r_base := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hper_h).trans ?_)
        rw [Finset.sum_const, nsmul_eq_mul]
      calc ‖(ArithmeticFunction.moebius f' : ℂ)‖ * (f : ℝ) *
            ‖∑ h ∈ (Hset_fn d₂ d₃).filter (fun h => (f : ℤ) ∣ h),
              ∑ r₁ ∈ Ip, ∑ d₁ ∈ D1_filtV d₂ d₃ e_φ f', d1TermV d₂ d₃ f' h r₁ d₁‖
          ≤ 1 * (f : ℝ) * ((((Hset_fn d₂ d₃).filter (fun h => (f : ℤ) ∣ h)).card : ℝ) * B_r_base) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (norm_moebius_le_one f') (Nat.cast_nonneg _))
              hsum_h (norm_nonneg _) (by positivity)
        _ = (((f * ((Hset_fn d₂ d₃).filter (fun h => (f : ℤ) ∣ h)).card : ℕ) : ℝ)) * B_r_base := by
            push_cast; ring
        _ ≤ (2 * (H : ℝ)) * B_r_base :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_mult) hBr_nn
    have hcard_d3p : ((d₃p.divisors.card : ℕ) : ℝ) ≤ M_τ1 := by
      have h1 : d₃p.divisors.card ≤ d₃.divisors.card :=
        ExceptionalModuli.divisors_card_le_of_dvd hd3p_dvd_3 (by omega)
      exact (by exact_mod_cast h1 : ((d₃p.divisors.card : ℕ) : ℝ) ≤ _).trans hτ_d3
    have hper_eφ : ∀ e_φ ∈ E_supp,
        ‖(((1 : ℝ) / (e_φ.totient : ℝ) : ℝ) : ℂ) * ∑ f' ∈ d₃p.divisors, fTermV e_φ f'‖ ≤
        ((1 : ℝ) / (e_φ.totient : ℝ)) * (M_τ1 * ((2 * (H : ℝ)) * B_r_base)) := by
      intro e_φ he_φ
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / (e_φ.totient : ℝ))]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (hper_f' e_φ he_φ)).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard_d3p (by positivity)
    have hsum_all_eφ :
        ‖∑ e_φ ∈ E_supp, (((1 : ℝ) / (e_φ.totient : ℝ) : ℝ) : ℂ) *
          ∑ f' ∈ d₃p.divisors, fTermV e_φ f'‖ ≤
        (3 * (1 + Real.log ((3 * D₁ : ℕ) : ℝ))) * (M_τ1 * ((2 * (H : ℝ)) * B_r_base)) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hper_eφ).trans ?_)
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hsum_eφ (by positivity)
    have hLH_6 : ((L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ)) * (2 * (H : ℝ)) ≤ 6 * X_scale := by
      have hDm_pos : (0 : ℝ) < ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos hD₁_1 hmL_pos
      have hLQ_pos : (0 : ℝ) < (L_Q : ℝ) := by exact_mod_cast hLQ_1
      calc ((L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ)) * (2 * (H : ℝ))
          ≤ ((L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ)) *
              (2 * ((3 * (D₁ : ℝ) * (mL_fn d₂ d₃ : ℝ) / (L_Q : ℝ)) * X_scale)) :=
            mul_le_mul_of_nonneg_left (by linarith [hH_prop.1]) (by positivity)
        _ = 6 * X_scale := by
            push_cast
            field_simp [hLQ_pos.ne', (show (D₁ : ℝ) ≠ 0 by positivity),
              (show (mL_fn d₂ d₃ : ℝ) ≠ 0 by positivity)]
            ring
    have hIp_le : (Ip.card : ℝ) ≤ ((R₂ - R₁ : ℕ) : ℝ) := by
      have h1 : Ip.card ≤ R₂ - R₁ := (Finset.card_filter_le _ _).trans (by simp [Nat.card_Ioc])
      exact_mod_cast h1
    have hd3_phi : ((Ip.card : ℝ) / (d₃.totient : ℝ)) * (d₃ : ℝ) ≤
        2 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) := by
      have h1 := ExceptionalModuli.div_totient_le_two_mul_one_add_log d₃ hd₃_I.1
      have h2 : Real.log (d₃ : ℝ) ≤ Real.log (B : ℝ) :=
        Real.log_le_log (by exact_mod_cast hd₃_I.1) (by exact_mod_cast hd₃_I.2)
      calc ((Ip.card : ℝ) / (d₃.totient : ℝ)) * (d₃ : ℝ)
          = (Ip.card : ℝ) * ((d₃ : ℝ) / (d₃.totient : ℝ)) := by ring
        _ ≤ ((R₂ - R₁ : ℕ) : ℝ) * (2 * (1 + Real.log (B : ℝ))) :=
            mul_le_mul hIp_le (h1.trans (by linarith)) (by positivity) (by positivity)
        _ = 2 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) := by ring
    have hβ23 : |β d₂ * β d₃| ≤ M_β ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul (hβ_bd d₂ hd₂) (hβ_bd d₃ hd₃) (abs_nonneg _) hMβ).trans_eq (by ring)
    change ‖((β d₂ * β d₃ : ℝ) : ℂ) * (((Ip.card : ℝ) / (d₃.totient : ℝ) : ℝ) : ℂ) *
      ((((L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ) : ℝ) : ℂ) *
        ∑ e_φ ∈ E_supp, (((1 : ℝ) / (e_φ.totient : ℝ) : ℝ) : ℂ) *
          ∑ f' ∈ d₃p.divisors, fTermV e_φ f')‖ ≤ K_V
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (Ip.card : ℝ) / (d₃.totient : ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ (L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ))]
    set Core_V : ℝ := 196 * C_sm * M_τ1 ^ 2 * X_scale ^ 2 * W_osc ^ 2 *
      (1 / (D₁ : ℝ)) *
      (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
      (2 * Real.log ((B * R₂ : ℕ) : ℝ) + 6)
    have hBr_split : B_r_base = (d₃ : ℝ) * Core_V := by dsimp [B_r_base, Core_V]; ring
    calc |β d₂ * β d₃| * ((Ip.card : ℝ) / (d₃.totient : ℝ)) *
          (((L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ)) *
            ‖∑ e_φ ∈ E_supp, (((1 : ℝ) / (e_φ.totient : ℝ) : ℝ) : ℂ) *
              ∑ f' ∈ d₃p.divisors, fTermV e_φ f'‖)
        ≤ M_β ^ 2 * ((Ip.card : ℝ) / (d₃.totient : ℝ)) *
          (((L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ)) *
            ((3 * (1 + Real.log ((3 * D₁ : ℕ) : ℝ))) * (M_τ1 * ((2 * (H : ℝ)) * B_r_base)))) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right hβ23 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
            (mul_le_mul_of_nonneg_left hsum_all_eφ
              (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
            (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (norm_nonneg _))
            (mul_nonneg (sq_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      _ = M_β ^ 2 * (3 * (1 + Real.log ((3 * D₁ : ℕ) : ℝ))) * M_τ1 * Core_V *
            ((((Ip.card : ℝ) / (d₃.totient : ℝ)) * (d₃ : ℝ)) *
             (((L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ)) * (2 * (H : ℝ)))) := by
          rw [hBr_split]; ring
      _ ≤ M_β ^ 2 * (3 * (1 + Real.log ((3 * D₁ : ℕ) : ℝ))) * M_τ1 * Core_V *
            ((2 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ))) * (6 * X_scale)) := by
          have hCV_nn : 0 ≤ Core_V := by dsimp only [Core_V]; positivity
          apply mul_le_mul_of_nonneg_left
            (mul_le_mul hd3_phi hLH_6
              (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity))
              (by positivity))
            (by positivity)
      _ = K_V := by dsimp only [K_V, Core_V]; ring
  have hcard_S2 : (S₂.card : ℝ) ≤ (B : ℝ) := by
    have h1 : S₂.card ≤ B :=
      (Finset.card_le_card hS₂_sub).trans
        ((Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc]))
    exact_mod_cast h1
  refine (norm_sum_le _ _).trans ?_
  have hper_d2 : ∀ d₂ ∈ S₂, ‖∑ d₃ ∈ S₂, pairTermV d₂ d₃‖ ≤ (B : ℝ) * K_V := by
    intro d₂ hd₂
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (hper_d23 d₂ hd₂)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard_S2 hKV_nn
  refine (Finset.sum_le_sum hper_d2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (S₂.card : ℝ) * ((B : ℝ) * K_V)
      ≤ (B : ℝ) * ((B : ℝ) * K_V) :=
        mul_le_mul_of_nonneg_right hcard_S2 (mul_nonneg (Nat.cast_nonneg _) hKV_nn)
    _ ≤ 15000 * C_sm * M_β ^ 2 * M_τ1 ^ 3 * X_scale ^ 3 * W_osc ^ 2 *
          (B : ℝ) ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ)) *
          (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
          (1 + Real.log (B : ℝ)) *
          (1 + Real.log ((3 * D₁ : ℕ) : ℝ)) *
          (2 * Real.log ((B * R₂ : ℕ) : ℝ) + 6) := by
        dsimp [K_V]
        have hbase_nn : 0 ≤ C_sm * M_β ^ 2 * M_τ1 ^ 3 * X_scale ^ 3 * W_osc ^ 2 *
            (B : ℝ) ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ)) *
            (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
            (1 + Real.log (B : ℝ)) *
            (1 + Real.log ((3 * D₁ : ℕ) : ℝ)) *
            (2 * Real.log ((B * R₂ : ℕ) : ℝ) + 6) := by positivity
        nlinarith

/-- Symmetry `T_V2 = T_V1` obtained by swapping `(d₂, d₃) ∈ S₂ × S₂`. -/
lemma two_factor_V2_eq_V1
    (N : ℕ) (Ip S₂ D₁_supp : Finset ℕ) (Hfn : ℕ → ℕ)
    (β : ℕ → ℝ) (D₁ L_Q : ℕ) (Q₀ : ℝ) :
    (∑ d₁ ∈ D₁_supp, ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
      ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
        ((β d₂ * β d₃ : ℝ) : ℂ) *
        (let g := Nat.gcd d₂ d₃
         let d₂p := d₂ / g
         let d₃p := d₃ / g
         let m_L := g * d₂p * d₃p
         let L := d₁ * m_L
         let Hset := (Finset.Icc (-(Hfn m_L : ℤ)) (Hfn m_L : ℤ)).filter (fun h : ℤ => h ≠ 0)
         (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) *
           (((Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ) : ℝ) : ℂ) *
           ∑ h ∈ Hset,
             SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
               SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
               ∑ r₂ ∈ Ip,
                 ∑ a ∈ (Finset.range L).filter
                     (fun a => (a * r₂) % (d₁ * d₃) = N % (d₁ * d₃) ∧ Nat.Coprime a d₂p),
                   SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)))) =
    (∑ d₁ ∈ D₁_supp, ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
      ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
        ((β d₂ * β d₃ : ℝ) : ℂ) *
        (let g := Nat.gcd d₂ d₃
         let d₂p := d₂ / g
         let d₃p := d₃ / g
         let m_L := g * d₂p * d₃p
         let L := d₁ * m_L
         let Hset := (Finset.Icc (-(Hfn m_L : ℤ)) (Hfn m_L : ℤ)).filter (fun h : ℤ => h ≠ 0)
         (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) *
           (((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ) : ℝ) : ℂ) *
           ∑ h ∈ Hset,
             SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
               SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
               ∑ r₁ ∈ Ip,
                 ∑ a ∈ (Finset.range L).filter
                     (fun a => (a * r₁) % (d₁ * d₂) = N % (d₁ * d₂) ∧ Nat.Coprime a d₃p),
                   SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)))) := by
  apply Finset.sum_congr rfl; intro d₁ _
  refine congrArg₂ (· * ·) rfl ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro d₂ _
  apply Finset.sum_congr rfl; intro d₃ _
  have hβ : β d₃ * β d₂ = β d₂ * β d₃ := mul_comm _ _
  have hgcd : Nat.gcd d₃ d₂ = Nat.gcd d₂ d₃ := Nat.gcd_comm d₃ d₂
  have hmL : Nat.gcd d₂ d₃ * (d₃ / Nat.gcd d₂ d₃) * (d₂ / Nat.gcd d₂ d₃) =
      Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃) := by ring
  dsimp only
  rw [hβ, hgcd, hmL]

end WeakChen17693
