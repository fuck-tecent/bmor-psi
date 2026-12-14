import Mathlib
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibWTwoFactorDiag

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.TwoFactorSmoothDiag
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset BigOperators
open scoped FourierTransform ComplexConjugate Classical

namespace WeakChen17693

/-! ### Part 1: Non-Dependent Modular Inverse, Möbius Indicator & Smooth Kloosterman AP Bound -/

/-- Total wrapper for `(((a : ZMod q)⁻¹).val)` avoiding dependent `NeZero q` binders inside sums. -/
noncomputable def zmodInvNat (q a : ℕ) : ℕ :=
  if hq : q = 0 then 0 else
    let _ : NeZero q := ⟨hq⟩
    (((a : ZMod q)⁻¹).val)

lemma zmodInvNat_eq (q a : ℕ) [hq : NeZero q] :
    zmodInvNat q a = (((a : ZMod q)⁻¹).val) := by
  unfold zmodInvNat
  split_ifs with h0
  · exact False.elim ((NeZero.ne q) h0)
  · rfl

/-- Total wrapper for `(((a : ZMod q)⁻¹).val)` on integer arguments. -/
noncomputable def zmodInvInt (q : ℕ) (a : ℤ) : ℕ :=
  if hq : q = 0 then 0 else
    let _ : NeZero q := ⟨hq⟩
    (((a : ZMod q)⁻¹).val)

lemma zmodInvInt_eq (q : ℕ) (a : ℤ) [hq : NeZero q] :
    zmodInvInt q a = (((a : ZMod q)⁻¹).val) := by
  unfold zmodInvInt
  split_ifs with h0
  · exact False.elim ((NeZero.ne q) h0)
  · rfl

lemma zmodInvNat_coprime {q a : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q) :
    Nat.Coprime (zmodInvNat q a) q := by
  let _ : NeZero q := ⟨by omega⟩
  rw [zmodInvNat_eq, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hcop
  exact ⟨⟨(a : ZMod q)⁻¹, (a : ZMod q), ZMod.inv_mul_of_unit _ hu, ZMod.mul_inv_of_unit _ hu⟩, rfl⟩

lemma norm_moebius_le_one (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  by_cases hsq : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, Int.cast_pow, Int.cast_neg,
      Int.cast_one, norm_pow, norm_neg, norm_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, norm_zero]
    norm_num

/-- Möbius expansion of `Nat.Coprime d M` for `1 ≤ M`. -/
lemma sum_moebius_divisors_gcd_eq {d M : ℕ} (hM : 1 ≤ M) :
    (∑ e ∈ M.divisors, if e ∣ d then (ArithmeticFunction.moebius e : ℂ) else 0) =
      if Nat.Coprime d M then (1 : ℂ) else 0 := by
  set g := Nat.gcd d M
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right d hM
  have hdiv_eq : M.divisors.filter (fun e => e ∣ d) = g.divisors := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨heM, _⟩, hed⟩
      exact ⟨Nat.dvd_gcd hed heM, by omega⟩
    · rintro ⟨heg, _⟩
      exact ⟨⟨heg.trans (Nat.gcd_dvd_right d M), by omega⟩, heg.trans (Nat.gcd_dvd_left d M)⟩
  rw [← Finset.sum_filter, hdiv_eq]
  have hmz : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) g =
      (1 : ArithmeticFunction ℤ) g := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hmz
  have hmz_sum : (∑ e ∈ g.divisors, ArithmeticFunction.moebius e) = if g = 1 then 1 else 0 := by
    have h1 : (∑ x ∈ g.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
        ∑ e ∈ g.divisors, ArithmeticFunction.moebius e := by
      rw [Nat.sum_divisorsAntidiagonal (fun a b =>
        ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
      apply Finset.sum_congr rfl
      intro e he
      have hq_ne : g / e ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd hg_pos (Nat.mem_divisors.mp he).1)
          (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 hg_pos)).ne'
      simp [ArithmeticFunction.zeta_apply, hq_ne]
    rw [← h1, hmz]
  have hcast : (∑ e ∈ g.divisors, (ArithmeticFunction.moebius e : ℂ)) =
      (((∑ e ∈ g.divisors, ArithmeticFunction.moebius e : ℤ)) : ℂ) := by
    push_cast; rfl
  rw [hcast, hmz_sum]
  dsimp [g]
  by_cases hc : Nat.Coprime d M
  · rw [ite_eq_left hc, ite_eq_left hc.gcd_eq_one]; simp
  · have hne : Nat.gcd d M ≠ 1 := hc
    rw [ite_eq_right hc, ite_eq_right hne]; simp

/-- Product of distinct prime factors of `M` that do not divide `f`. -/
def coprimeRest (M f : ℕ) : ℕ :=
  ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ f), p

lemma coprimeRest_props {M f : ℕ} (hM : 1 ≤ M) :
    1 ≤ coprimeRest M f ∧
    coprimeRest M f ∣ M ∧
    Nat.Coprime (coprimeRest M f) f ∧
    (∀ d : ℕ, (Nat.Coprime d f ∧ Nat.Coprime d M) ↔
      (Nat.Coprime d f ∧ Nat.Coprime d (coprimeRest M f))) := by
  have hM0 : M ≠ 0 := by omega
  let P0 := M.primeFactors.filter (fun p => ¬ p ∣ f)
  have hpr0 : ∀ p ∈ P0, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hpos : 1 ≤ coprimeRest M f :=
    Finset.one_le_prod fun p hp => (hpr0 p hp).one_le
  have hdvd : coprimeRest M f ∣ M := by
    have haux : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → S ⊆ M.primeFactors → (∏ p ∈ S, p) ∣ M := by
      intro S
      induction S using Finset.induction with
      | empty => intros; simp
      | insert p s hps ih =>
        intro hprS hsubS
        rw [Finset.prod_insert hps]
        have hp_pr := hprS p (Finset.mem_insert_self p s)
        have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp (hsubS (Finset.mem_insert_self p s))).2.1
        have hs_dvd := ih (fun q hq => hprS q (Finset.mem_insert_of_mem hq))
          (fun q hq => hsubS (Finset.mem_insert_of_mem hq))
        have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
          Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes hp_pr (hprS q (Finset.mem_insert_of_mem hq))).mpr
              (fun h => hps (h ▸ hq))
        exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hs_dvd
    exact haux P0 hpr0 (Finset.filter_subset _ _)
  have hcop_f : Nat.Coprime (coprimeRest M f) f :=
    Nat.Coprime.prod_left fun p hp =>
      (hpr0 p hp).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hp).2
  refine ⟨hpos, hdvd, hcop_f, fun d => ⟨?_, ?_⟩⟩
  · rintro ⟨hdf, hdM⟩
    exact ⟨hdf, Nat.Coprime.coprime_dvd_right hdvd hdM⟩
  · rintro ⟨hdf, hdR⟩
    refine ⟨hdf, ?_⟩
    by_contra hnc
    obtain ⟨p, hp_pr, hpd, hpM⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    by_cases hpf : p ∣ f
    · have hg1 := Nat.dvd_gcd hpd hpf
      rw [hdf.gcd_eq_one] at hg1
      exact hp_pr.not_dvd_one hg1
    · have hp_in_P : p ∈ P0 :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, hpM, hM0⟩, hpf⟩
      have hp_dvd_R : p ∣ coprimeRest M f := Finset.dvd_prod_of_mem id hp_in_P
      have hg2 := Nat.dvd_gcd hpd hp_dvd_R
      rw [hdR.gcd_eq_one] at hg2
      exact hp_pr.not_dvd_one hg2

/-- Bijection between `{d₁ ∈ Finset.Icc 1 N_hi : Odd d₁ ∧ m_step ∣ d₁}` and
`Finset.range ((N_hi + m_step) / (2 * m_step))` when `1 ≤ m_step` and `Odd m_step`. -/
lemma odd_mult_Icc_eq_image_range {N_hi m_step : ℕ} (hm : 1 ≤ m_step) (hm_odd : Odd m_step) :
    (Finset.Icc 1 N_hi).filter (fun d => Odd d ∧ m_step ∣ d) =
      (Finset.range ((N_hi + m_step) / (2 * m_step))).image
        (fun t => (2 * m_step) * t + m_step) := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨hd1, hdN⟩, hd_odd, k, rfl⟩
    have hk_odd : Odd k := (Nat.odd_mul.mp hd_odd).2
    obtain ⟨t, rfl⟩ := hk_odd
    refine ⟨t, ?_, by ring⟩
    have hle : (t + 1) * (2 * m_step) ≤ N_hi + m_step := by
      calc (t + 1) * (2 * m_step) = m_step * (2 * t + 1) + m_step := by ring
        _ ≤ N_hi + m_step := Nat.add_le_add_right hdN m_step
    have hdiv : t + 1 ≤ (N_hi + m_step) / (2 * m_step) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr hle
    omega
  · rintro ⟨t, ht, rfl⟩
    have hlt : (t + 1) * (2 * m_step) ≤ N_hi + m_step := by
      have h1 : t + 1 ≤ (N_hi + m_step) / (2 * m_step) := by omega
      exact (Nat.mul_le_mul_right (2 * m_step) h1).trans (Nat.div_mul_le_self _ _)
    have hhi : (2 * m_step) * t + m_step ≤ N_hi := by
      have : (t + 1) * (2 * m_step) = ((2 * m_step) * t + m_step) + m_step := by ring
      omega
    refine ⟨⟨by omega, hhi⟩, ?_, ⟨2 * t + 1, by ring⟩⟩
    obtain ⟨u, rfl⟩ := hm_odd
    exact ⟨(2 * u + 1) * t + u, by ring⟩

/-- Unified smooth `d₁` Kloosterman bound over
`{d₁ ∈ Icc 1 (3 * D₁) : Odd d₁ ∧ Coprime d₁ f ∧ Coprime d₁ M_cop ∧ e_φ ∣ d₁}`
modulo squarefree `q = f * r₁`, supporting both `p_div = false` and `p_div = true`. -/
theorem smooth_d1_coprime_kloosterman_bound :
    ∃ C_sm : ℝ, 0 < C_sm ∧
    ∀ (D₁ M_cop e_φ f r₁ d_mult : ℕ) (p_div : Bool) (A : ℤ) (α β : ℝ),
      4 ≤ D₁ → 1 ≤ M_cop → 1 ≤ e_φ → 1 ≤ f → Odd f → Squarefree f →
      r₁.Prime → 6 * D₁ < r₁ → f < r₁ →
      Nat.Coprime d_mult (f * r₁) →
      let q := f * r₁
      ‖∑ d₁ ∈ (Finset.Icc 1 (3 * D₁)).filter
            (fun d₁ => Odd d₁ ∧ Nat.Coprime d₁ f ∧ Nat.Coprime d₁ M_cop ∧ e_φ ∣ d₁),
          (if p_div then ((1 / (d₁ : ℝ) : ℝ) : ℂ) else 1) *
            SwitchSqrt.weightKernel α β ((d₁ : ℝ) / (D₁ : ℝ)) *
            SwitchSqrt.eC (((A : ℝ) * (zmodInvNat q (d_mult * d₁) : ℝ)) / (q : ℝ))‖ ≤
        C_sm * (if p_div then 1 / (D₁ : ℝ) else 1) *
          (M_cop.divisors.card : ℝ) *
          (1 + |α| + |β|) ^ 2 *
          ((q.divisors.card : ℝ) *
            Real.sqrt ((Nat.gcd A.natAbs q : ℝ) * (q : ℝ)) *
            (2 * Real.log (q : ℝ) + 6)) := by
  obtain ⟨C_wk, hCwk, hwk⟩ := smooth_weightKernel_kloosterman_ap_le
  refine ⟨4 * C_wk, by positivity, ?_⟩
  intro D₁ M_cop e_φ f r₁ d_mult p_div A α β
    hD₁ hM heφ hf hf_odd hf_sq hr₁ h6D_r1 hf_r1 hd_cop q
  have hq_pos : 1 ≤ q := Nat.mul_pos hf hr₁.pos
  let _ : NeZero q := ⟨by omega⟩
  have hcop_fr : Nat.Coprime f r₁ :=
    (hr₁.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hf hf_r1)).symm
  have hq_sq : Squarefree q := Nat.squarefree_mul_iff.mpr ⟨hcop_fr, hf_sq, hr₁.squarefree⟩
  have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (show 0 < D₁ by omega)
  obtain ⟨hR_pos, hR_dvd, hR_cop_f, hR_iff⟩ := coprimeRest_props (M := M_cop) (f := f) hM
  set R_rest := coprimeRest M_cop f
  let term_d1 (d₁ : ℕ) : ℂ :=
    (if p_div then ((1 / (d₁ : ℝ) : ℝ) : ℂ) else 1) *
      SwitchSqrt.weightKernel α β ((d₁ : ℝ) / (D₁ : ℝ)) *
      SwitchSqrt.eC (((A : ℝ) * (zmodInvNat q (d_mult * d₁) : ℝ)) / (q : ℝ))
  let Base := (Finset.Icc 1 (3 * D₁)).filter (fun d₁ => Odd d₁ ∧ Nat.Coprime d₁ f ∧ e_φ ∣ d₁)
  have hexp_mob :
      (∑ d₁ ∈ (Finset.Icc 1 (3 * D₁)).filter
          (fun d₁ => Odd d₁ ∧ Nat.Coprime d₁ f ∧ Nat.Coprime d₁ M_cop ∧ e_φ ∣ d₁), term_d1 d₁) =
      ∑ e ∈ R_rest.divisors, (ArithmeticFunction.moebius e : ℂ) *
        ∑ d₁ ∈ (Finset.Icc 1 (3 * D₁)).filter
            (fun d₁ => Odd d₁ ∧ Nat.Coprime d₁ f ∧ Nat.lcm e e_φ ∣ d₁), term_d1 d₁ := by
    have h1 : (Finset.Icc 1 (3 * D₁)).filter
          (fun d₁ => Odd d₁ ∧ Nat.Coprime d₁ f ∧ Nat.Coprime d₁ M_cop ∧ e_φ ∣ d₁) =
        Base.filter (fun d₁ => Nat.Coprime d₁ R_rest) := by
      ext d₁
      simp only [Base, Finset.mem_filter]
      have hiff := hR_iff d₁
      tauto
    rw [h1, Finset.sum_filter (s := Base)]
    have h2 : ∀ d₁ ∈ Base,
        (if Nat.Coprime d₁ R_rest then term_d1 d₁ else 0) =
        ∑ e ∈ R_rest.divisors,
          (if e ∣ d₁ then (ArithmeticFunction.moebius e : ℂ) * term_d1 d₁ else 0) := by
      intro d₁ _
      have hmob := sum_moebius_divisors_gcd_eq (d := d₁) hR_pos
      have hm2 := congrArg (· * term_d1 d₁) hmob
      rw [Finset.sum_mul] at hm2
      calc (if Nat.Coprime d₁ R_rest then term_d1 d₁ else 0)
          = (if Nat.Coprime d₁ R_rest then (1 : ℂ) else 0) * term_d1 d₁ := by
            by_cases hc : Nat.Coprime d₁ R_rest <;> simp [hc]
        _ = ∑ e ∈ R_rest.divisors,
              (if e ∣ d₁ then (ArithmeticFunction.moebius e : ℂ) else 0) * term_d1 d₁ := hm2.symm
        _ = ∑ e ∈ R_rest.divisors,
              (if e ∣ d₁ then (ArithmeticFunction.moebius e : ℂ) * term_d1 d₁ else 0) := by
            apply Finset.sum_congr rfl; intro e _; by_cases hed : e ∣ d₁ <;> simp [hed]
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    rw [Finset.mul_sum, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d₁
    simp only [Base, Finset.mem_filter, Nat.lcm_dvd_iff]
    tauto
  change ‖∑ d₁ ∈ (Finset.Icc 1 (3 * D₁)).filter
      (fun d₁ => Odd d₁ ∧ Nat.Coprime d₁ f ∧ Nat.Coprime d₁ M_cop ∧ e_φ ∣ d₁), term_d1 d₁‖ ≤ _
  rw [hexp_mob]
  set B_kl : ℝ := C_wk * (1 + |α| + |β|) ^ 2 *
    ((q.divisors.card : ℝ) *
      Real.sqrt ((Nat.gcd A.natAbs q : ℝ) * (q : ℝ)) *
      (2 * Real.log (q : ℝ) + 6))
  have hB_nn : 0 ≤ B_kl := by
    dsimp [B_kl]
    have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq_pos)
    positivity
  have hper_e : ∀ e ∈ R_rest.divisors,
      ‖(ArithmeticFunction.moebius e : ℂ) *
        ∑ d₁ ∈ (Finset.Icc 1 (3 * D₁)).filter
            (fun d₁ => Odd d₁ ∧ Nat.Coprime d₁ f ∧ Nat.lcm e e_φ ∣ d₁), term_d1 d₁‖ ≤
      4 * (if p_div then 1 / (D₁ : ℝ) else 1) * B_kl := by
    intro e _
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_moebius_le_one e)).trans ?_
    set m_step := Nat.lcm e e_φ
    set S_e := (Finset.Icc 1 (3 * D₁)).filter
      (fun d₁ => Odd d₁ ∧ Nat.Coprime d₁ f ∧ m_step ∣ d₁)
    by_cases hne : S_e.Nonempty
    · obtain ⟨d_wit, hd_wit⟩ := hne
      have hdw_f := Finset.mem_filter.mp hd_wit
      have hdw_I := Finset.mem_Icc.mp hdw_f.1
      have hm_pos : 1 ≤ m_step := Nat.pos_of_dvd_of_pos hdw_f.2.2.2 hdw_I.1
      have hm_le : m_step ≤ 3 * D₁ := (Nat.le_of_dvd hdw_I.1 hdw_f.2.2.2).trans hdw_I.2
      have hm_odd : Odd m_step := by
        obtain ⟨k, hk⟩ := hdw_f.2.2.2
        rw [hk] at hdw_f
        exact (Nat.odd_mul.mp hdw_f.2.1).1
      have hm_cop_f : Nat.Coprime m_step f :=
        Nat.Coprime.coprime_dvd_left hdw_f.2.2.2 hdw_f.2.2.1
      set L_t := (3 * D₁ + m_step) / (2 * m_step)
      have hLt_pos : 1 ≤ L_t := Nat.div_pos (by omega) (by omega)
      have hLt_le : L_t ≤ 2 * D₁ := by
        dsimp [L_t]
        refine (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr ?_
        nlinarith
      set k_mod := d_mult * (2 * m_step)
      set b_mod : ℤ := ((d_mult * m_step : ℕ) : ℤ)
      have hk_cop_q : Nat.Coprime k_mod q := by
        dsimp [k_mod, q]
        refine hd_cop.mul_left ?_
        have h2_q : Nat.Coprime 2 (f * r₁) := by
          have hr1_odd : Odd r₁ := hr₁.odd_of_ne_two (by omega)
          exact Nat.coprime_two_left.mpr (hf_odd.mul hr1_odd)
        have hm_r1 : Nat.Coprime m_step r₁ :=
          (hr₁.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm_pos (by omega))).symm
        exact h2_q.mul_left (hm_cop_f.mul_right hm_r1)
      have hLt_q : ∀ j ≤ L_t, j ≤ q / Nat.gcd k_mod q := by
        intro j hj
        rw [hk_cop_q.gcd_eq_one, Nat.div_one]
        calc j ≤ L_t := hj
          _ ≤ 2 * D₁ := hLt_le
          _ ≤ r₁ := by omega
          _ ≤ f * r₁ := Nat.le_mul_of_pos_left r₁ hf
      have hunit_iff : ∀ t < L_t,
          Nat.Coprime ((2 * m_step) * t + m_step) f ↔
          IsUnit (((k_mod : ℤ) * (t : ℤ) + b_mod : ℤ) : ZMod q) := by
        intro t ht
        set d_t := (2 * m_step) * t + m_step
        have hdt_mem : d_t ∈ (Finset.Icc 1 (3 * D₁)).filter (fun d => Odd d ∧ m_step ∣ d) := by
          rw [odd_mult_Icc_eq_image_range hm_pos hm_odd]
          exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩
        have hdt_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hdt_mem).1
        have hdt_r1 : Nat.Coprime d_t r₁ :=
          (hr₁.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hdt_I.1 (by omega))).symm
        have heq_int : ((k_mod : ℤ) * (t : ℤ) + b_mod : ℤ) = ((d_mult * d_t : ℕ) : ℤ) := by
          dsimp [k_mod, b_mod, d_t]; ring
        rw [heq_int, Int.cast_natCast, ZMod.isUnit_iff_coprime]
        dsimp [q]
        constructor
        · intro hdf
          exact hd_cop.mul_left (hdf.mul_right hdt_r1)
        · intro hprod
          exact Nat.Coprime.coprime_dvd_right (dvd_mul_right f r₁)
            (Nat.Coprime.coprime_dvd_left (dvd_mul_left d_t d_mult) hprod)
      have hSe_eq :
          S_e = ((Finset.range L_t).filter
            (fun t : ℕ => IsUnit (((k_mod : ℤ) * (t : ℤ) + b_mod : ℤ) : ZMod q))).image
            (fun t => (2 * m_step) * t + m_step) := by
        have h1 : S_e = ((Finset.Icc 1 (3 * D₁)).filter
            (fun d => Odd d ∧ m_step ∣ d)).filter (fun d => Nat.Coprime d f) := by
          ext d; simp only [S_e, Finset.mem_filter]; tauto
        rw [h1, odd_mult_Icc_eq_image_range hm_pos hm_odd]
        ext d
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨t, ht, rfl⟩, hdf⟩
          exact ⟨t, ⟨ht, (hunit_iff t ht).mp hdf⟩, rfl⟩
        · rintro ⟨t, ⟨ht, hu⟩, rfl⟩
          exact ⟨⟨t, ht, rfl⟩, (hunit_iff t ht).mpr hu⟩
      have hinj_t : ∀ a b : ℕ, (2 * m_step) * a + m_step = (2 * m_step) * b + m_step → a = b := by
        intro a b h
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * m_step) (Nat.add_right_cancel h)
      change ‖∑ d₁ ∈ S_e, term_d1 d₁‖ ≤ _
      rw [hSe_eq, Finset.sum_image (fun a _ b _ h => hinj_t a b h)]
      set k_u : ℝ := ((2 * m_step : ℕ) : ℝ) / (D₁ : ℝ)
      set b_u : ℝ := (m_step : ℝ) / (D₁ : ℝ)
      have hterm_t : ∀ t : ℕ,
          term_d1 ((2 * m_step) * t + m_step) =
          (if p_div then ((1 / (((2 * m_step) * t + m_step : ℕ) : ℝ) : ℝ) : ℂ) else 1) *
            (SwitchSqrt.weightKernel α β (k_u * (t : ℝ) + b_u) *
              SwitchSqrt.eC (((A : ℝ) *
                (((((k_mod : ℤ) * (t : ℤ) + b_mod : ℤ) : ZMod q)⁻¹).val : ℝ)) / (q : ℝ))) := by
        intro t
        dsimp [term_d1, k_u, b_u]
        rw [zmodInvNat_eq q (d_mult * ((2 * m_step) * t + m_step))]
        have hu_eq : (((2 * m_step) * t + m_step : ℕ) : ℝ) / (D₁ : ℝ) =
            (((2 * m_step : ℕ) : ℝ) / (D₁ : ℝ)) * (t : ℝ) + (m_step : ℝ) / (D₁ : ℝ) := by
          push_cast; field_simp [hD1_pos.ne']
        have hmod_eq : (((k_mod : ℤ) * (t : ℤ) + b_mod : ℤ) : ZMod q) =
            ((d_mult * ((2 * m_step) * t + m_step) : ℕ) : ZMod q) := by
          dsimp [k_mod, b_mod]; push_cast; ring
        rw [hu_eq, hmod_eq, mul_assoc]
      have hprefix : ∀ j ≤ L_t,
          ‖∑ t ∈ (Finset.range j).filter
              (fun t : ℕ => IsUnit (((k_mod : ℤ) * (t : ℤ) + b_mod : ℤ) : ZMod q)),
            SwitchSqrt.weightKernel α β (k_u * (t : ℝ) + b_u) *
              SwitchSqrt.eC (((A : ℝ) *
                (((((k_mod : ℤ) * (t : ℤ) + b_mod : ℤ) : ZMod q)⁻¹).val : ℝ)) / (q : ℝ))‖ ≤ B_kl := by
        intro j hj
        have h := hwk q j k_mod hq_sq b_mod A α β k_u b_u (hLt_q j hj)
        simpa [B_kl, mul_assoc] using h
      cases p_div
      · have hcongr0 :
            (∑ t ∈ (Finset.range L_t).filter
                (fun t : ℕ => IsUnit (((k_mod : ℤ) * (t : ℤ) + b_mod : ℤ) : ZMod q)),
              term_d1 ((2 * m_step) * t + m_step)) =
            ∑ t ∈ (Finset.range L_t).filter
                (fun t : ℕ => IsUnit (((k_mod : ℤ) * (t : ℤ) + b_mod : ℤ) : ZMod q)),
              SwitchSqrt.weightKernel α β (k_u * (t : ℝ) + b_u) *
                SwitchSqrt.eC (((A : ℝ) *
                  (((((k_mod : ℤ) * (t : ℤ) + b_mod : ℤ) : ZMod q)⁻¹).val : ℝ)) / (q : ℝ)) := by
          apply Finset.sum_congr rfl; intro t _; rw [hterm_t t]; simp
        rw [hcongr0]
        simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
        exact (hprefix L_t le_rfl).trans (by linarith)
      · simp only [↓reduceIte]
        let f_ab (i : ℕ) : ℂ :=
          if IsUnit (((k_mod : ℤ) * ((i - 1 : ℕ) : ℤ) + b_mod : ℤ) : ZMod q) then
            SwitchSqrt.weightKernel α β (k_u * ((i - 1 : ℕ) : ℝ) + b_u) *
              SwitchSqrt.eC (((A : ℝ) *
                (((((k_mod : ℤ) * ((i - 1 : ℕ) : ℤ) + b_mod : ℤ) : ZMod q)⁻¹).val : ℝ)) / (q : ℝ))
          else 0
        let w_ab (i : ℕ) : ℝ :=
          min (2 / (D₁ : ℝ)) (1 / (((2 * m_step) * (i - 1) + m_step : ℕ) : ℝ))
        have hw_nn : ∀ i, 0 < i → i ≤ L_t → 0 ≤ w_ab i := fun i _ _ =>
          le_min (by positivity) (by positivity)
        have hw_dec : ∀ i, 0 < i → i < L_t → w_ab (i + 1) ≤ w_ab i := by
          intro i _ _
          dsimp [w_ab]
          apply min_le_min_left
          have h1 : (0 : ℝ) < (((2 * m_step) * (i - 1) + m_step : ℕ) : ℝ) := by
            exact_mod_cast (show 0 < (2 * m_step) * (i - 1) + m_step by omega)
          have h2 : (((2 * m_step) * (i - 1) + m_step : ℕ) : ℝ) ≤
              (((2 * m_step) * ((i + 1) - 1) + m_step : ℕ) : ℝ) := by
            exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) m_step
          exact one_div_le_one_div_of_le h1 h2
        have hpref_ab : ∀ j, 0 ≤ j → j ≤ L_t → ‖∑ i ∈ Finset.Ioc 0 j, f_ab i‖ ≤ B_kl := by
          intro j _ hj
          have hbij : (∑ i ∈ Finset.Ioc 0 j, f_ab i) =
              ∑ t ∈ (Finset.range j).filter
                  (fun t : ℕ => IsUnit (((k_mod : ℤ) * (t : ℤ) + b_mod : ℤ) : ZMod q)),
                SwitchSqrt.weightKernel α β (k_u * (t : ℝ) + b_u) *
                  SwitchSqrt.eC (((A : ℝ) *
                    (((((k_mod : ℤ) * (t : ℤ) + b_mod : ℤ) : ZMod q)⁻¹).val : ℝ)) / (q : ℝ)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
            · intro i hi
              have := Finset.mem_Ioc.mp hi; exact Finset.mem_range.mpr (by omega)
            · intro i₁ hi₁ i₂ hi₂ heq
              have := (Finset.mem_Ioc.mp hi₁).1; have := (Finset.mem_Ioc.mp hi₂).1; omega
            · intro t ht
              exact ⟨t + 1, Finset.mem_Ioc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩,
                by omega⟩
            · intro i _; dsimp [f_ab]
          rw [hbij]; exact hprefix j hj
        have hsum_eq_ab :
            (∑ t ∈ (Finset.range L_t).filter
                (fun t : ℕ => IsUnit (((k_mod : ℤ) * (t : ℤ) + b_mod : ℤ) : ZMod q)),
              term_d1 ((2 * m_step) * t + m_step)) =
            ∑ i ∈ Finset.Ioc 0 L_t, (w_ab i : ℂ) * f_ab i := by
          rw [Finset.sum_filter]
          symm
          refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
          · intro i hi; have := Finset.mem_Ioc.mp hi; exact Finset.mem_range.mpr (by omega)
          · intro i₁ hi₁ i₂ hi₂ heq
            have := (Finset.mem_Ioc.mp hi₁).1; have := (Finset.mem_Ioc.mp hi₂).1; omega
          · intro t ht
            exact ⟨t + 1, Finset.mem_Ioc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩,
              by omega⟩
          · intro i _
            dsimp only [f_ab, w_ab]
            by_cases hu : IsUnit (((k_mod : ℤ) * ((i - 1 : ℕ) : ℤ) + b_mod : ℤ) : ZMod q)
            · rw [ite_eq_left hu, ite_eq_left hu, hterm_t (i - 1)]
              simp only [↓reduceIte]
              by_cases hcap : 2 / (D₁ : ℝ) ≤ 1 / (((2 * m_step) * (i - 1) + m_step : ℕ) : ℝ)
              · have hd_pos : (0 : ℝ) < (((2 * m_step) * (i - 1) + m_step : ℕ) : ℝ) := by
                  exact_mod_cast (show 0 < (2 * m_step) * (i - 1) + m_step by omega)
                have hle_half : k_u * ((i - 1 : ℕ) : ℝ) + b_u ≤ 1 / 2 := by
                  have hu_eq : k_u * ((i - 1 : ℕ) : ℝ) + b_u =
                      (((2 * m_step) * (i - 1) + m_step : ℕ) : ℝ) / (D₁ : ℝ) := by
                    dsimp [k_u, b_u]; push_cast; field_simp [hD1_pos.ne']
                  rw [hu_eq, div_le_iff₀ hD1_pos]
                  rw [div_le_div_iff₀ hD1_pos hd_pos] at hcap
                  linarith
                rw [SwitchSqrt.weightKernel_eq_zero_of_le hle_half]
                simp
              · push Not at hcap
                rw [min_eq_right hcap.le]
            · rw [ite_eq_right hu, ite_eq_right hu, mul_zero]
        rw [hsum_eq_ab]
        have hab_res := SwitchSqrt.abel_Ioc_norm_le hLt_pos f_ab w_ab hw_nn hw_dec hpref_ab
        have hw1 : w_ab 1 ≤ 2 / (D₁ : ℝ) := min_le_left _ _
        calc ‖∑ i ∈ Finset.Ioc 0 L_t, (w_ab i : ℂ) * f_ab i‖
            ≤ 2 * w_ab 1 * B_kl := hab_res
          _ ≤ 2 * (2 / (D₁ : ℝ)) * B_kl :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw1 zero_le_two) hB_nn
          _ = 4 * (1 / (D₁ : ℝ)) * B_kl := by ring
    · change ‖∑ d₁ ∈ S_e, term_d1 d₁‖ ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
      cases p_div <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> positivity
  have hcard_R : (R_rest.divisors.card : ℝ) ≤ (M_cop.divisors.card : ℝ) := by
    exact_mod_cast ExceptionalModuli.divisors_card_le_of_dvd hR_dvd (by omega)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hper_e).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hfac_nn : 0 ≤ 4 * (if p_div then 1 / (D₁ : ℝ) else 1) * B_kl := by
    cases p_div <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> positivity
  calc (R_rest.divisors.card : ℝ) * (4 * (if p_div then 1 / (D₁ : ℝ) else 1) * B_kl)
      ≤ (M_cop.divisors.card : ℝ) * (4 * (if p_div then 1 / (D₁ : ℝ) else 1) * B_kl) :=
        mul_le_mul_of_nonneg_right hcard_R hfac_nn
    _ = 4 * C_wk * (if p_div then 1 / (D₁ : ℝ) else 1) *
          (M_cop.divisors.card : ℝ) * (1 + |α| + |β|) ^ 2 *
          ((q.divisors.card : ℝ) *
            Real.sqrt ((Nat.gcd A.natAbs q : ℝ) * (q : ℝ)) *
            (2 * Real.log (q : ℝ) + 6)) := by
        dsimp [B_kl]; ring

/-! ### Part 2: Smooth Weight-Kernel Helpers, Diagonal Reciprocity & `two_factor_Wdiag_bound` -/

/-- Conversion of the Poisson Fourier factor times smooth Bezout phase `eC (h * N / (L * r₁))`
into `(L_Q / (D₁ * m_L)) * weightKernel α β (d₁ / D₁)`. -/
lemma bump_to_weightKernel_eq
    {D₁ d₁ m_L L_Q r₁ N : ℕ} {Q₀ : ℝ} (h : ℤ)
    (hD₁ : 1 ≤ D₁) (hd₁ : 1 ≤ d₁) (hmL : 1 ≤ m_L) (hr₁ : 1 ≤ r₁) :
    let L := d₁ * m_L
    ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
      (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) *
      SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
      SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
      SwitchSqrt.eC (((h : ℝ) * (N : ℝ)) / ((L : ℝ) * (r₁ : ℝ))) =
    (((L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
      SwitchSqrt.weightKernel
        ((h : ℝ) * (L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ))
        ((h : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * m_L : ℕ) : ℝ))
        ((d₁ : ℝ) / (D₁ : ℝ)) := by
  intro L
  have hD1R : (D₁ : ℝ) ≠ 0 := by exact_mod_cast (show D₁ ≠ 0 by omega)
  have hd1R : (d₁ : ℝ) ≠ 0 := by exact_mod_cast (show d₁ ≠ 0 by omega)
  have hmLR : (m_L : ℝ) ≠ 0 := by exact_mod_cast (show m_L ≠ 0 by omega)
  have hr1R : (r₁ : ℝ) ≠ 0 := by exact_mod_cast (show r₁ ≠ 0 by omega)
  unfold SwitchSqrt.weightKernel
  have heC :
      SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
        SwitchSqrt.eC (((h : ℝ) * (N : ℝ)) / ((L : ℝ) * (r₁ : ℝ))) =
      SwitchSqrt.eC (-((h : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * m_L : ℕ) : ℝ)) /
        ((d₁ : ℝ) / (D₁ : ℝ))) := by
    rw [← SwitchSqrt.eC_add]
    congr 1
    dsimp [L]
    push_cast
    field_simp [hD1R, hd1R, hmLR, hr1R]
    ring
  have hhat :
      (h : ℝ) * (L_Q : ℝ) / (L : ℝ) =
      ((h : ℝ) * (L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ)) / ((d₁ : ℝ) / (D₁ : ℝ)) := by
    dsimp [L]
    push_cast
    field_simp [hD1R, hd1R, hmLR]
  have hpre :
      ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
        (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) =
      (((L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
        ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) / ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    dsimp [L]
    push_cast
    field_simp [hD1R, hd1R, hmLR]
  calc ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
          (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) *
          SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
          SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
          SwitchSqrt.eC (((h : ℝ) * (N : ℝ)) / ((L : ℝ) * (r₁ : ℝ)))
      = (((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
          (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ)) *
          SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
          (SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
            SwitchSqrt.eC (((h : ℝ) * (N : ℝ)) / ((L : ℝ) * (r₁ : ℝ)))) := by ring
    _ = _ := by rw [hpre, hhat, heC]; ring

/-- Reusable `(1 + |α| + |β|) ^ 2 ≤ 49 * X_scale ^ 2 * W_osc ^ 2` bound on an interior rectangle. -/
lemma one_add_abs_alpha_beta_sq_le
    {D₁ m_L L_Q r₁ N : ℕ} {h : ℤ} {Q₀ X_scale W_osc : ℝ}
    (hD₁ : 1 ≤ D₁) (hmL : 1 ≤ m_L) (hLQ : 1 ≤ L_Q)
    (hX : 1 ≤ X_scale) (hW : 1 ≤ W_osc)
    (hh_le : (h.natAbs : ℝ) ≤ (3 * (D₁ : ℝ) * (m_L : ℝ) / (L_Q : ℝ)) * X_scale)
    (hQ₀_le : |Q₀ - (N : ℝ) / (r₁ : ℝ)| ≤ (L_Q : ℝ) * W_osc) :
    (1 + |(h : ℝ) * (L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ)| +
      |(h : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * m_L : ℕ) : ℝ)|) ^ 2 ≤
      49 * X_scale ^ 2 * W_osc ^ 2 := by
  have hDm_pos : (0 : ℝ) < ((D₁ * m_L : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hD₁ hmL
  have hLQ_pos : (0 : ℝ) < (L_Q : ℝ) := by exact_mod_cast hLQ
  have habs_h : |(h : ℝ)| = (h.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hα : |(h : ℝ) * (L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ)| ≤ 3 * X_scale := by
    rw [abs_div, abs_mul, habs_h, abs_of_pos hLQ_pos, abs_of_pos hDm_pos]
    calc (h.natAbs : ℝ) * (L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ)
        ≤ ((3 * (D₁ : ℝ) * (m_L : ℝ) / (L_Q : ℝ)) * X_scale) * (L_Q : ℝ) /
            ((D₁ * m_L : ℕ) : ℝ) := by
          apply div_le_div_of_nonneg_right _ hDm_pos.le
          exact mul_le_mul_of_nonneg_right hh_le hLQ_pos.le
      _ = 3 * X_scale := by
          push_cast
          field_simp [hLQ_pos.ne', (show (D₁ : ℝ) ≠ 0 by positivity),
            (show (m_L : ℝ) ≠ 0 by positivity)]
  have hβ : |(h : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * m_L : ℕ) : ℝ)| ≤
      3 * X_scale * W_osc := by
    rw [abs_div, abs_mul, habs_h, abs_of_pos hDm_pos]
    calc (h.natAbs : ℝ) * |Q₀ - (N : ℝ) / (r₁ : ℝ)| / ((D₁ * m_L : ℕ) : ℝ)
        ≤ ((3 * (D₁ : ℝ) * (m_L : ℝ) / (L_Q : ℝ)) * X_scale) *
            ((L_Q : ℝ) * W_osc) / ((D₁ * m_L : ℕ) : ℝ) := by
          apply div_le_div_of_nonneg_right _ hDm_pos.le
          exact mul_le_mul hh_le hQ₀_le (abs_nonneg _) (by positivity)
      _ = 3 * X_scale * W_osc := by
          push_cast
          field_simp [hLQ_pos.ne', (show (D₁ : ℝ) ≠ 0 by positivity),
            (show (m_L : ℝ) ≠ 0 by positivity)]
  have h1_le : (1 : ℝ) ≤ X_scale * W_osc := by nlinarith
  have hX_le : X_scale ≤ X_scale * W_osc := le_mul_of_one_le_right (by linarith) hW
  have hsum :
      1 + |(h : ℝ) * (L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ)| +
        |(h : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * m_L : ℕ) : ℝ)| ≤
      7 * (X_scale * W_osc) := by linarith
  calc (1 + |(h : ℝ) * (L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ)| +
          |(h : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * m_L : ℕ) : ℝ)|) ^ 2
      ≤ (7 * (X_scale * W_osc)) ^ 2 := pow_le_pow_left₀ (by positivity) hsum 2
    _ = 49 * X_scale ^ 2 * W_osc ^ 2 := by ring

/-- Reusable sum over `r₁ ∈ Ip = (Ioc R₁ R₂).filter Prime` splitting into `r₁ ∤ N` (`≤ R₂ - R₁` primes)
and `r₁ ∣ N` (`≤ 2` primes when `1 ≤ N < R₁ ^ 3`). -/
lemma sum_Ip_sqrt_gcd_le
    {N R₁ R₂ : ℕ} (hN : 1 ≤ N) (hcube : N < R₁ ^ 3) (_hR : R₁ < R₂)
    (F : ℕ → ℝ)
    (hF_ndvd : ∀ r ∈ (Finset.Ioc R₁ R₂).filter Nat.Prime, ¬ (r ∣ N) → F r ≤ Real.sqrt (R₂ : ℝ))
    (hF_dvd : ∀ r ∈ (Finset.Ioc R₁ R₂).filter Nat.Prime, r ∣ N → F r ≤ (R₂ : ℝ)) :
    ∑ r ∈ (Finset.Ioc R₁ R₂).filter Nat.Prime, F r ≤
      2 * (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) := by
  let Ip := (Finset.Ioc R₁ R₂).filter Nat.Prime
  have hsplit : ∑ r ∈ Ip, F r =
      (∑ r ∈ Ip.filter (fun r => ¬ (r ∣ N)), F r) +
      (∑ r ∈ Ip.filter (fun r => r ∣ N), F r) := by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  have h1 : ∑ r ∈ Ip.filter (fun r => ¬ (r ∣ N)), F r ≤
      ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) := by
    calc ∑ r ∈ Ip.filter (fun r => ¬ (r ∣ N)), F r
        ≤ ∑ _r ∈ Ip.filter (fun r => ¬ (r ∣ N)), Real.sqrt (R₂ : ℝ) :=
          Finset.sum_le_sum (fun r hr =>
            hF_ndvd r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2)
      _ = ((Ip.filter (fun r => ¬ (r ∣ N))).card : ℝ) * Real.sqrt (R₂ : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          have hle : (Ip.filter (fun r => ¬ (r ∣ N))).card ≤ R₂ - R₁ :=
            ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans
              (by simp [Nat.card_Ioc])
          exact_mod_cast hle
  have h2 : ∑ r ∈ Ip.filter (fun r => r ∣ N), F r ≤ 2 * (R₂ : ℝ) := by
    have hcard2 : (Ip.filter (fun r => r ∣ N)).card ≤ 2 :=
      card_primes_gt_dvd_le_two hN hcube Ip (fun r hr =>
        ⟨(Finset.mem_filter.mp hr).2, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1⟩)
    calc ∑ r ∈ Ip.filter (fun r => r ∣ N), F r
        ≤ ∑ _r ∈ Ip.filter (fun r => r ∣ N), (R₂ : ℝ) :=
          Finset.sum_le_sum (fun r hr =>
            hF_dvd r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2)
      _ = ((Ip.filter (fun r => r ∣ N)).card : ℝ) * (R₂ : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (R₂ : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2) (Nat.cast_nonneg _)
  have hnn : 0 ≤ ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) := by positivity
  change ∑ r ∈ Ip, F r ≤ _
  linarith

/-- Exact Bezout reciprocity for the diagonal CRT solution `crtPairSol (d₁ * g) d₂p d₃p N r₁ r₁`. -/
lemma crtPairSol_diag_reciprocity
    {N d₁ d₂ d₃ r₁ : ℕ} (h : ℤ)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd₃ : 1 ≤ d₃) (hr₁ : 1 ≤ r₁)
    (_hcop12 : Nat.Coprime d₁ d₂) (hcop13 : Nat.Coprime d₁ d₃)
    (_hsq2 : Squarefree d₂) (hsq3 : Squarefree d₃)
    (hr_cop : Nat.Coprime r₁ (d₁ * d₂ * d₃)) :
    let g := Nat.gcd d₂ d₃
    let d₂p := d₂ / g
    let d₃p := d₃ / g
    let m_L := g * d₂p * d₃p
    let L := d₁ * m_L
    SwitchSqrt.eC (((h : ℝ) * (crtPairSol (d₁ * g) d₂p d₃p N r₁ r₁ : ℝ)) / (L : ℝ)) =
      SwitchSqrt.eC (((h : ℝ) * (N : ℝ)) / ((L : ℝ) * (r₁ : ℝ))) *
        SwitchSqrt.eC ((((- h * (N : ℤ) * (zmodInvNat r₁ m_L : ℤ) : ℤ) : ℝ) *
          (zmodInvNat (1 * r₁) (1 * d₁) : ℝ)) / ((1 * r₁ : ℕ) : ℝ)) := by
  intro g d₂p d₃p m_L L
  let _ : NeZero r₁ := ⟨by omega⟩
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left d₃ hd₂
  have hd2_eq : g * d₂p = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ d₃)
  have hd3_eq : g * d₃p = d₃ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₂ d₃)
  have hd2p_pos : 1 ≤ d₂p := Nat.div_pos (Nat.le_of_dvd hd₂ (Nat.gcd_dvd_left d₂ d₃)) hg_pos
  have hd3p_pos : 1 ≤ d₃p := Nat.div_pos (Nat.le_of_dvd hd₃ (Nat.gcd_dvd_right d₂ d₃)) hg_pos
  have hcop_23 : Nat.Coprime d₂p d₃p := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop_g3 : Nat.Coprime g d₃p := (Nat.squarefree_mul_iff.mp (hd3_eq.symm ▸ hsq3)).1
  have hcop_1_3p : Nat.Coprime d₁ d₃p :=
    Nat.Coprime.coprime_dvd_right ⟨g, by rw [mul_comm, hd3_eq]⟩ hcop13
  have hcop_d1g_3p : Nat.Coprime (d₁ * g) d₃p := hcop_1_3p.mul_left hcop_g3
  have hcop_q1_3p : Nat.Coprime (d₁ * g * d₂p) d₃p := hcop_d1g_3p.mul_left hcop_23
  have hL_assoc : L = d₁ * g * d₂p * d₃p := by dsimp [L, m_L]; ring
  have hL_pos : 1 ≤ L := by
    rw [hL_assoc]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd₁ hg_pos) hd2p_pos) hd3p_pos
  let _ : NeZero L := ⟨by omega⟩
  have hr_L : Nat.Coprime r₁ L := by
    have hdvd : L ∣ d₁ * d₂ * d₃ := ⟨g, by dsimp [L, m_L]; rw [← hd2_eq, ← hd3_eq]; ring⟩
    exact Nat.Coprime.coprime_dvd_right hdvd hr_cop
  set m₀ := crtPairSol (d₁ * g) d₂p d₃p N r₁ r₁
  have hm₀_eq : m₀ = congSol L N r₁ := by
    have hm₀_lt : m₀ < L := by
      rw [hL_assoc]
      exact crtPairSol_lt (Nat.mul_pos hd₁ hg_pos) hd2p_pos hd3p_pos hcop_q1_3p N r₁ r₁
    refine (congSol_spec hL_pos hr_L hm₀_lt).mp ?_
    have hh : Nat.Coprime (d₁ * g * d₂p) d₃p ∧ 1 ≤ d₁ * g * d₂p * d₃p :=
      ⟨hcop_q1_3p, hL_assoc ▸ hL_pos⟩
    have hm_def : m₀ = (Nat.chineseRemainder hcop_q1_3p
        (congSol (d₁ * g * d₂p) N r₁) (congSol d₃p N r₁)).1 % (d₁ * g * d₂p * d₃p) := by
      dsimp [m₀, crtPairSol]; rw [dite_eq_left hh]
    have hm1 : m₀ % (d₁ * g * d₂p) = congSol (d₁ * g * d₂p) N r₁ := by
      rw [hm_def, Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),
        (Nat.chineseRemainder hcop_q1_3p _ _).2.1,
        Nat.mod_eq_of_lt (congSol_lt (Nat.mul_pos (Nat.mul_pos hd₁ hg_pos) hd2p_pos) N r₁)]
    have hm3 : m₀ % d₃p = congSol d₃p N r₁ := by
      rw [hm_def, Nat.mod_mod_of_dvd _ (dvd_mul_left _ _),
        (Nat.chineseRemainder hcop_q1_3p _ _).2.2,
        Nat.mod_eq_of_lt (congSol_lt hd3p_pos N r₁)]
    have hr_q1 : Nat.Coprime r₁ (d₁ * g * d₂p) :=
      Nat.Coprime.coprime_dvd_right ⟨d₃p, hL_assoc⟩ hr_L
    have hr_3p : Nat.Coprime r₁ d₃p :=
      Nat.Coprime.coprime_dvd_right ⟨d₁ * g * d₂p, by rw [hL_assoc, mul_comm]⟩ hr_L
    have hc1 : (m₀ * r₁) % (d₁ * g * d₂p) = N % (d₁ * g * d₂p) := by
      rw [← Nat.mod_mul_mod, hm1]
      exact (congSol_spec (Nat.mul_pos (Nat.mul_pos hd₁ hg_pos) hd2p_pos) hr_q1
        (congSol_lt (Nat.mul_pos (Nat.mul_pos hd₁ hg_pos) hd2p_pos) N r₁)).mpr rfl
    have hc3 : (m₀ * r₁) % d₃p = N % d₃p := by
      rw [← Nat.mod_mul_mod, hm3]
      exact (congSol_spec hd3p_pos hr_3p (congSol_lt hd3p_pos N r₁)).mpr rfl
    rw [hL_assoc]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_q1_3p).mp ⟨hc1, hc3⟩
  have hm₀_eC :
      SwitchSqrt.eC (((h : ℝ) * (m₀ : ℝ)) / (L : ℝ)) =
      SwitchSqrt.eC ((((h * (N : ℤ) : ℤ) : ℝ) * (((r₁ : ZMod L)⁻¹).val : ℝ)) / (L : ℝ)) := by
    have hdvd_L : (L : ℤ) ∣ ((m₀ : ℤ) - (N : ℤ) * ((((r₁ : ZMod L)⁻¹).val : ℕ) : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hm₀_eq]
      unfold congSol
      split_ifs with h0
      · omega
      · rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨z, hz⟩ := hdvd_L
    apply SwitchSqrt.eC_eq_of_int_sub (k := h * z)
    have hzR : (m₀ : ℝ) - (N : ℝ) * (((r₁ : ZMod L)⁻¹).val : ℝ) = (L : ℝ) * (z : ℝ) := by
      exact_mod_cast hz
    have hLR_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
    push_cast
    field_simp [hLR_ne]
    linear_combination (h : ℝ) * hzR
  change SwitchSqrt.eC (((h : ℝ) * (m₀ : ℝ)) / (L : ℝ)) = _
  rw [hm₀_eC]
  have hrec := SwitchSqrt.bezout_reciprocity_eC hr₁ hL_pos hr_L (h * (N : ℤ))
  rw [hrec, mul_comm]
  rw [one_mul r₁, one_mul d₁, zmodInvNat_eq r₁ m_L, zmodInvNat_eq r₁ d₁]
  refine congrArg₂ (· * ·) ?_ ?_
  · push_cast; ring_nf
  · have hu_d1 : IsUnit ((d₁ : ℕ) : ZMod r₁) :=
      (ZMod.isUnit_iff_coprime d₁ r₁).mpr
        (Nat.Coprime.coprime_dvd_right (dvd_mul_right d₁ m_L) hr_L).symm
    have hu_mL : IsUnit ((m_L : ℕ) : ZMod r₁) :=
      (ZMod.isUnit_iff_coprime m_L r₁).mpr
        (Nat.Coprime.coprime_dvd_right (dvd_mul_left m_L d₁) hr_L).symm
    have hdvd_r1 : (r₁ : ℤ) ∣
        ((((L : ZMod r₁)⁻¹).val : ℤ) -
          (((m_L : ZMod r₁)⁻¹).val : ℤ) * (((d₁ : ZMod r₁)⁻¹).val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hL_z : (L : ZMod r₁) = (m_L : ZMod r₁) * (d₁ : ZMod r₁) := by
        dsimp [L]; push_cast; ring
      rw [hL_z]
      have hprod_u : IsUnit ((m_L : ZMod r₁) * (d₁ : ZMod r₁)) := hu_mL.mul hu_d1
      have hinv_eq : ((m_L : ZMod r₁) * (d₁ : ZMod r₁))⁻¹ =
          (m_L : ZMod r₁)⁻¹ * (d₁ : ZMod r₁)⁻¹ := by
        apply hprod_u.mul_left_cancel
        rw [ZMod.mul_inv_of_unit _ hprod_u]
        symm
        calc ((m_L : ZMod r₁) * (d₁ : ZMod r₁)) * ((m_L : ZMod r₁)⁻¹ * (d₁ : ZMod r₁)⁻¹)
            = ((m_L : ZMod r₁) * (m_L : ZMod r₁)⁻¹) * ((d₁ : ZMod r₁) * (d₁ : ZMod r₁)⁻¹) := by ring
          _ = 1 * 1 := by rw [ZMod.mul_inv_of_unit _ hu_mL, ZMod.mul_inv_of_unit _ hu_d1]
          _ = 1 := mul_one 1
      rw [hinv_eq, sub_self]
    obtain ⟨w, hw⟩ := hdvd_r1
    apply SwitchSqrt.eC_eq_of_int_sub (k := -(h * (N : ℤ)) * w)
    have hwR : (((L : ZMod r₁)⁻¹).val : ℝ) -
        (((m_L : ZMod r₁)⁻¹).val : ℝ) * (((d₁ : ZMod r₁)⁻¹).val : ℝ) =
        (r₁ : ℝ) * (w : ℝ) := by exact_mod_cast hw
    have hr1R_ne : (r₁ : ℝ) ≠ 0 := by exact_mod_cast (show r₁ ≠ 0 by omega)
    push_cast
    field_simp [hr1R_ne]
    linear_combination (-(h : ℝ) * (N : ℝ)) * hwR

/-- `T_Wdiag` (`r₁ = r₂`, `h ≠ 0`) bound via Bezout reciprocity and
`smooth_d1_coprime_kloosterman_bound` on prime modulus `r₁`. -/
theorem two_factor_Wdiag_bound :
    ∃ C_Wd : ℝ, 0 < C_Wd ∧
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
             ∑ h ∈ Hset,
               SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                 SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                 ∑ r₁ ∈ Ip,
                   SwitchSqrt.eC (((h : ℝ) *
                     (crtPairSol (d₁ * g) d₂p d₃p N r₁ r₁ : ℝ)) / (L : ℝ)))‖ ≤
        C_Wd * M_β ^ 2 * M_τ1 * X_scale ^ 3 * W_osc ^ 2 *
          (B : ℝ) ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
          (2 * Real.log (R₂ : ℝ) + 6) := by
  obtain ⟨C_sm, hCsm, hsm⟩ := smooth_d1_coprime_kloosterman_bound
  refine ⟨1200 * C_sm, by positivity, ?_⟩
  intro N R₁ R₂ Q₁ Q₂ D₁ B S₂ Hfn β Q₀ M_β M_τ1 X_scale W_osc
    hN hcube hD₁ hB h6D_R1 hB_R1 hR hQ hX hWosc hMβ hβ_bd hS₂_sub hMτ1 hτ1_bd hH_bd hQ0_bd
    Ip L_Q D₁_supp
  have hD₁_1 : 1 ≤ D₁ := by omega
  have hLQ_1 : 1 ≤ L_Q := by dsimp [L_Q]; omega
  let mL_fn (d₂ d₃ : ℕ) : ℕ := Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)
  let Hset_fn (d₂ d₃ : ℕ) : Finset ℤ :=
    (Finset.Icc (-(Hfn (mL_fn d₂ d₃) : ℤ)) (Hfn (mL_fn d₂ d₃) : ℤ)).filter (fun h : ℤ => h ≠ 0)
  let d1Term (d₂ d₃ : ℕ) (h : ℤ) (r₁ d₁ : ℕ) : ℂ :=
    SwitchSqrt.weightKernel
      ((h : ℝ) * (L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ))
      ((h : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ))
      ((d₁ : ℝ) / (D₁ : ℝ)) *
    SwitchSqrt.eC ((((- h * (N : ℤ) * (zmodInvNat r₁ (mL_fn d₂ d₃) : ℤ) : ℤ) : ℝ) *
      (zmodInvNat (1 * r₁) (1 * d₁) : ℝ)) / ((1 * r₁ : ℕ) : ℝ))
  let D1_filt (d₂ d₃ : ℕ) : Finset ℕ :=
    (Finset.Icc 1 (3 * D₁)).filter
      (fun d₁ => Odd d₁ ∧ Nat.Coprime d₁ 1 ∧ Nat.Coprime d₁ (N * d₂ * d₃) ∧ 1 ∣ d₁)
  let pairTerm (d₂ d₃ : ℕ) : ℂ :=
    ((β d₂ * β d₃ : ℝ) : ℂ) *
      ((((L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ) : ℝ) : ℂ) *
        ∑ h ∈ Hset_fn d₂ d₃, ∑ r₁ ∈ Ip, ∑ d₁ ∈ D1_filt d₂ d₃, d1Term d₂ d₃ h r₁ d₁)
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
             ∑ h ∈ Hset,
               SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                 SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                 ∑ r₁ ∈ Ip,
                   SwitchSqrt.eC (((h : ℝ) *
                     (crtPairSol (d₁ * g) d₂p d₃p N r₁ r₁ : ℝ)) / (L : ℝ)))) =
      ∑ d₂ ∈ S₂, ∑ d₃ ∈ S₂, pairTerm d₂ d₃ := by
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
               ∑ h ∈ Hset,
                 SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                   SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                   ∑ r₁ ∈ Ip,
                     SwitchSqrt.eC (((h : ℝ) *
                       (crtPairSol (d₁ * g) d₂p d₃p N r₁ r₁ : ℝ)) / (L : ℝ))) =
        ∑ d₂ ∈ S₂, ∑ d₃ ∈ S₂,
          if (Nat.Coprime d₁ d₂ ∧ Nat.Coprime d₁ d₃) then
            ((β d₂ * β d₃ : ℝ) : ℂ) *
              ((((L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ) : ℝ) : ℂ) *
                ∑ h ∈ Hset_fn d₂ d₃, ∑ r₁ ∈ Ip, d1Term d₂ d₃ h r₁ d₁)
          else 0 := by
      intro d₁ hd₁
      have hd₁_f := Finset.mem_filter.mp hd₁
      have hd₁_I := Finset.mem_Icc.mp hd₁_f.1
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
          dsimp only [Hset_fn, mL_fn, d1Term]
          set m_L := Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)
          set Hset := (Finset.Icc (-(Hfn m_L : ℤ)) (Hfn m_L : ℤ)).filter (fun h : ℤ => h ≠ 0)
          have hpull_β :
              ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
                (((β d₂ * β d₃ : ℝ) : ℂ) *
                  ((((L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
                    ∑ h ∈ Hset,
                      SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ)) *
                        SwitchSqrt.eC (-(h : ℝ) * Q₀ / ((d₁ * m_L : ℕ) : ℝ)) *
                        ∑ r₁ ∈ Ip,
                          SwitchSqrt.eC (((h : ℝ) *
                            (crtPairSol (d₁ * Nat.gcd d₂ d₃) (d₂ / Nat.gcd d₂ d₃)
                              (d₃ / Nat.gcd d₂ d₃) N r₁ r₁ : ℝ)) / ((d₁ * m_L : ℕ) : ℝ)))) =
              ((β d₂ * β d₃ : ℝ) : ℂ) *
                ((((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
                  (((L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ)) *
                  ∑ h ∈ Hset,
                    SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ)) *
                      SwitchSqrt.eC (-(h : ℝ) * Q₀ / ((d₁ * m_L : ℕ) : ℝ)) *
                      ∑ r₁ ∈ Ip,
                        SwitchSqrt.eC (((h : ℝ) *
                          (crtPairSol (d₁ * Nat.gcd d₂ d₃) (d₂ / Nat.gcd d₂ d₃)
                            (d₃ / Nat.gcd d₂ d₃) N r₁ r₁ : ℝ)) / ((d₁ * m_L : ℕ) : ℝ))) := by ring
          rw [hpull_β]
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro h _
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r₁ hr₁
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
          have hrec := crtPairSol_diag_reciprocity (N := N) h hd₁_I.1 hd₂_I.1 hd₃_I.1 hr₁_pr.one_le
            hc12 hc13 hd₂_f.2.2.1 hd₃_f.2.2.1 hr_cop
          dsimp only at hrec
          rw [hrec]
          have hwk_eq := bump_to_weightKernel_eq (D₁ := D₁) (d₁ := d₁) (m_L := m_L)
            (L_Q := L_Q) (r₁ := r₁) (N := N) (Q₀ := Q₀) h hD₁_1 hd₁_I.1 hmL_pos hr₁_pr.one_le
          dsimp only at hwk_eq
          calc (((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
                (((L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ)) *
                (SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ)) *
                  SwitchSqrt.eC (-(h : ℝ) * Q₀ / ((d₁ * m_L : ℕ) : ℝ)) *
                  (SwitchSqrt.eC (((h : ℝ) * (N : ℝ)) / (((d₁ * m_L : ℕ) : ℝ) * (r₁ : ℝ))) *
                    SwitchSqrt.eC ((((- h * (N : ℤ) * (zmodInvNat r₁ m_L : ℤ) : ℤ) : ℝ) *
                      (zmodInvNat (1 * r₁) (1 * d₁) : ℝ)) / ((1 * r₁ : ℕ) : ℝ))))
              = (((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
                  (((L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
                  SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ)) *
                  SwitchSqrt.eC (-(h : ℝ) * Q₀ / ((d₁ * m_L : ℕ) : ℝ)) *
                  SwitchSqrt.eC (((h : ℝ) * (N : ℝ)) / (((d₁ * m_L : ℕ) : ℝ) * (r₁ : ℝ)))) *
                SwitchSqrt.eC ((((- h * (N : ℤ) * (zmodInvNat r₁ m_L : ℤ) : ℤ) : ℝ) *
                  (zmodInvNat (1 * r₁) (1 * d₁) : ℝ)) / ((1 * r₁ : ℕ) : ℝ)) := by ring
            _ = _ := by rw [hwk_eq]; ring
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
    have hset_eq : D₁_supp.filter (fun x => Nat.Coprime x d₂ ∧ Nat.Coprime x d₃) = D1_filt d₂ d₃ := by
      ext x
      simp only [D₁_supp, D1_filt, Finset.mem_filter, Nat.coprime_one_right_eq_true, one_dvd,
        Nat.coprime_mul_iff_right]
      tauto
    rw [hset_eq]
    dsimp [pairTerm]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro h _
    rw [Finset.sum_comm]
  rw [hswap]
  set K_pair : ℝ := 1176 * C_sm * M_β ^ 2 * M_τ1 * X_scale ^ 3 * W_osc ^ 2 *
    (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
    (2 * Real.log (R₂ : ℝ) + 6)
  have hR₂_ge1 : (1 : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast (show 1 ≤ R₂ by omega)
  have hlogR2_nn : 0 ≤ Real.log (R₂ : ℝ) := Real.log_nonneg hR₂_ge1
  have hKpair_nn : 0 ≤ K_pair := by dsimp [K_pair]; positivity
  have hper_d23 : ∀ d₂ ∈ S₂, ∀ d₃ ∈ S₂, ‖pairTerm d₂ d₃‖ ≤ K_pair := by
    intro d₂ hd₂ d₃ hd₃
    have hd₂_I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hS₂_sub hd₂)).1
    have hd₃_I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hS₂_sub hd₃)).1
    set g := Nat.gcd d₂ d₃
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left d₃ hd₂_I.1
    have hmL_eq : mL_fn d₂ d₃ = d₂ * (d₃ / g) := by
      dsimp [mL_fn, g]; rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ d₃)]
    have hmL_pos : 1 ≤ mL_fn d₂ d₃ := by
      rw [hmL_eq]
      exact Nat.mul_pos hd₂_I.1 (Nat.div_pos (Nat.le_of_dvd hd₃_I.1 (Nat.gcd_dvd_right _ _)) hg_pos)
    have hmL_le : mL_fn d₂ d₃ ≤ B ^ 2 := by
      rw [hmL_eq, sq]
      exact Nat.mul_le_mul hd₂_I.2 ((Nat.div_le_self _ _).trans hd₃_I.2)
    have hH_prop := hH_bd (mL_fn d₂ d₃) (Finset.mem_Icc.mpr ⟨hmL_pos, hmL_le⟩)
    set H := Hfn (mL_fn d₂ d₃)
    have hMcop_pos : 1 ≤ N * d₂ * d₃ := Nat.mul_pos (Nat.mul_pos hN hd₂_I.1) hd₃_I.1
    have hMcop_mem : N * d₂ * d₃ ∈ Finset.Icc 1 (N * B ^ 2) := by
      refine Finset.mem_Icc.mpr ⟨hMcop_pos, ?_⟩
      calc N * d₂ * d₃ = N * (d₂ * d₃) := by ring
        _ ≤ N * (B * B) := Nat.mul_le_mul_left N (Nat.mul_le_mul hd₂_I.2 hd₃_I.2)
        _ = N * B ^ 2 := by ring
    have hτ_le : (((N * d₂ * d₃).divisors.card : ℕ) : ℝ) ≤ M_τ1 := hτ1_bd _ hMcop_mem
    set B_h : ℝ := 196 * C_sm * M_τ1 * X_scale ^ 2 * W_osc ^ 2 *
      (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
      (2 * Real.log (R₂ : ℝ) + 6)
    have hBh_nn : 0 ≤ B_h := by dsimp [B_h]; positivity
    have hper_h : ∀ h ∈ Hset_fn d₂ d₃,
        ‖∑ r₁ ∈ Ip, ∑ d₁ ∈ D1_filt d₂ d₃, d1Term d₂ d₃ h r₁ d₁‖ ≤ B_h := by
      intro h hh
      have hh_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
      have hh_ne : h ≠ 0 := (Finset.mem_filter.mp hh).2
      have hh_abs_le : h.natAbs ≤ H := by omega
      have hh_scale : (h.natAbs : ℝ) ≤
          (3 * (D₁ : ℝ) * (mL_fn d₂ d₃ : ℝ) / (L_Q : ℝ)) * X_scale :=
        (by exact_mod_cast hh_abs_le : (h.natAbs : ℝ) ≤ (H : ℝ)).trans hH_prop.1
      let F_r1 (r₁ : ℕ) : ℝ :=
        Real.sqrt ((Nat.gcd ((- h * (N : ℤ) * (zmodInvNat r₁ (mL_fn d₂ d₃) : ℤ)).natAbs)
          (1 * r₁) : ℝ) * ((1 * r₁ : ℕ) : ℝ))
      set C_r : ℝ := 98 * C_sm * M_τ1 * X_scale ^ 2 * W_osc ^ 2 * (2 * Real.log (R₂ : ℝ) + 6)
      have hper_r1 : ∀ r₁ ∈ Ip,
          ‖∑ d₁ ∈ D1_filt d₂ d₃, d1Term d₂ d₃ h r₁ d₁‖ ≤ C_r * F_r1 r₁ := by
        intro r₁ hr₁
        have hr₁_pr : r₁.Prime := (Finset.mem_filter.mp hr₁).2
        have hr₁_I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₁).1
        have hsm_r1 := hsm D₁ (N * d₂ * d₃) 1 1 r₁ 1 false
          (- h * (N : ℤ) * (zmodInvNat r₁ (mL_fn d₂ d₃) : ℤ))
          ((h : ℝ) * (L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ))
          ((h : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ))
          hD₁ hMcop_pos le_rfl le_rfl odd_one squarefree_one hr₁_pr
          (by omega) hr₁_pr.one_lt (Nat.coprime_one_left _)
        have hcongr_d1 :
            (∑ d₁ ∈ D1_filt d₂ d₃, d1Term d₂ d₃ h r₁ d₁) =
            ∑ d₁ ∈ D1_filt d₂ d₃,
              (if false then ((1 / (d₁ : ℝ) : ℝ) : ℂ) else 1) *
                SwitchSqrt.weightKernel
                  ((h : ℝ) * (L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ))
                  ((h : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ))
                  ((d₁ : ℝ) / (D₁ : ℝ)) *
                SwitchSqrt.eC ((((- h * (N : ℤ) * (zmodInvNat r₁ (mL_fn d₂ d₃) : ℤ) : ℤ) : ℝ) *
                  (zmodInvNat (1 * r₁) (1 * d₁) : ℝ)) / ((1 * r₁ : ℕ) : ℝ)) := by
          apply Finset.sum_congr rfl; intro d₁ _; simp [d1Term]
        rw [hcongr_d1]
        refine hsm_r1.trans ?_
        simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
        have hosc49 := one_add_abs_alpha_beta_sq_le hD₁_1 hmL_pos hLQ_1 hX hWosc
          hh_scale (hQ0_bd r₁ hr₁)
        have hdiv_r1 : (((1 * r₁).divisors.card : ℕ) : ℝ) = 2 := by
          rw [one_mul, hr₁_pr.divisors, Finset.card_pair hr₁_pr.ne_one.symm]; norm_num
        have hlog_le : 2 * Real.log ((1 * r₁ : ℕ) : ℝ) + 6 ≤ 2 * Real.log (R₂ : ℝ) + 6 := by
          rw [one_mul]
          have : Real.log (r₁ : ℝ) ≤ Real.log (R₂ : ℝ) :=
            Real.log_le_log (by exact_mod_cast hr₁_pr.pos) (by exact_mod_cast hr₁_I.2)
          linarith
        rw [hdiv_r1]
        have h1 : C_sm * (((N * d₂ * d₃).divisors.card : ℕ) : ℝ) *
            (1 + |(h : ℝ) * (L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ)| +
              |(h : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ)|) ^ 2 ≤
            C_sm * M_τ1 * (49 * X_scale ^ 2 * W_osc ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hτ_le hCsm.le) hosc49 (by positivity) (by positivity)
        have h2 : 2 * F_r1 r₁ * (2 * Real.log ((1 * r₁ : ℕ) : ℝ) + 6) ≤
            2 * F_r1 r₁ * (2 * Real.log (R₂ : ℝ) + 6) :=
          mul_le_mul_of_nonneg_left hlog_le (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
        have h2_nn : 0 ≤ 2 * F_r1 r₁ * (2 * Real.log ((1 * r₁ : ℕ) : ℝ) + 6) := by
          have : 0 ≤ Real.log ((1 * r₁ : ℕ) : ℝ) :=
            Real.log_nonneg (by rw [one_mul]; exact_mod_cast hr₁_pr.one_le)
          exact mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (by positivity)
        calc C_sm * (((N * d₂ * d₃).divisors.card : ℕ) : ℝ) *
              (1 + |(h : ℝ) * (L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ)| +
                |(h : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ)|) ^ 2 *
              (2 * F_r1 r₁ * (2 * Real.log ((1 * r₁ : ℕ) : ℝ) + 6))
            ≤ (C_sm * M_τ1 * (49 * X_scale ^ 2 * W_osc ^ 2)) *
                (2 * F_r1 r₁ * (2 * Real.log (R₂ : ℝ) + 6)) :=
              mul_le_mul h1 h2 h2_nn (by positivity)
          _ = C_r * F_r1 r₁ := by dsimp [C_r]; ring
      have hsum_Fr1 : ∑ r₁ ∈ Ip, F_r1 r₁ ≤
          2 * (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) := by
        refine sum_Ip_sqrt_gcd_le hN hcube hR F_r1 ?_ ?_
        · intro r₁ hr₁ hndvd
          have hr₁_pr : r₁.Prime := (Finset.mem_filter.mp hr₁).2
          have hr₁_I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₁).1
          dsimp [F_r1]
          rw [one_mul]
          have hh_cop : Nat.Coprime h.natAbs r₁ :=
            (hr₁_pr.coprime_iff_not_dvd.mpr
              (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hh_ne)
                (lt_of_le_of_lt hh_abs_le (lt_trans hH_prop.2 hr₁_I.1)))).symm
          have hN_cop : Nat.Coprime N r₁ := (hr₁_pr.coprime_iff_not_dvd.mpr hndvd).symm
          have hmL_dvd : mL_fn d₂ d₃ ∣ d₂ * d₃ := by
            refine ⟨g, ?_⟩
            have h3g : g * (d₃ / g) = d₃ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₂ d₃)
            rw [hmL_eq]
            calc d₂ * d₃ = d₂ * (g * (d₃ / g)) := by rw [h3g]
              _ = d₂ * (d₃ / g) * g := by ring
          have hmL_cop : Nat.Coprime (mL_fn d₂ d₃) r₁ := by
            have hd2_r : Nat.Coprime d₂ r₁ :=
              (hr₁_pr.coprime_iff_not_dvd.mpr
                (Nat.not_dvd_of_pos_of_lt hd₂_I.1 (by omega))).symm
            have hd3_r : Nat.Coprime d₃ r₁ :=
              (hr₁_pr.coprime_iff_not_dvd.mpr
                (Nat.not_dvd_of_pos_of_lt hd₃_I.1 (by omega))).symm
            exact Nat.Coprime.coprime_dvd_left hmL_dvd (hd2_r.mul_left hd3_r)
          have hinv_cop : Nat.Coprime (zmodInvNat r₁ (mL_fn d₂ d₃)) r₁ :=
            zmodInvNat_coprime hr₁_pr.one_le hmL_cop
          have hA_abs : (- h * (N : ℤ) * (zmodInvNat r₁ (mL_fn d₂ d₃) : ℤ)).natAbs =
              h.natAbs * N * zmodInvNat r₁ (mL_fn d₂ d₃) := by
            rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast,
              Int.natAbs_natCast]
          rw [hA_abs, ((hh_cop.mul_left hN_cop).mul_left hinv_cop).gcd_eq_one, Nat.cast_one, one_mul]
          exact Real.sqrt_le_sqrt (by exact_mod_cast hr₁_I.2)
        · intro r₁ hr₁ _
          have hr₁_pr : r₁.Prime := (Finset.mem_filter.mp hr₁).2
          have hr₁_I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₁).1
          dsimp [F_r1]
          rw [one_mul]
          have hgcd_le : Nat.gcd ((- h * (N : ℤ) * (zmodInvNat r₁ (mL_fn d₂ d₃) : ℤ)).natAbs) r₁ ≤ r₁ :=
            Nat.le_of_dvd hr₁_pr.pos (Nat.gcd_dvd_right _ _)
          calc Real.sqrt ((Nat.gcd ((- h * (N : ℤ) * (zmodInvNat r₁ (mL_fn d₂ d₃) : ℤ)).natAbs) r₁ : ℝ) *
                (r₁ : ℝ))
              ≤ Real.sqrt ((R₂ : ℝ) * (R₂ : ℝ)) :=
                Real.sqrt_le_sqrt (mul_le_mul (by exact_mod_cast (hgcd_le.trans hr₁_I.2))
                  (by exact_mod_cast hr₁_I.2) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            _ = (R₂ : ℝ) := Real.sqrt_mul_self (Nat.cast_nonneg _)
      calc ‖∑ r₁ ∈ Ip, ∑ d₁ ∈ D1_filt d₂ d₃, d1Term d₂ d₃ h r₁ d₁‖
          ≤ ∑ r₁ ∈ Ip, C_r * F_r1 r₁ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hper_r1)
        _ = C_r * ∑ r₁ ∈ Ip, F_r1 r₁ := by rw [← Finset.mul_sum]
        _ ≤ C_r * (2 * (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_Fr1 (by dsimp [C_r]; positivity)
        _ = B_h := by dsimp [B_h, C_r]; ring
    have hcard_H : ((Hset_fn d₂ d₃).card : ℝ) ≤ 2 * (H : ℝ) := by
      have h0m : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := by simp
      have heq : Hset_fn d₂ d₃ = (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0 := by
        ext x; simp [Hset_fn, H, and_comm]
      have h1 : (Hset_fn d₂ d₃).card ≤ 2 * H := by
        rw [heq, Finset.card_erase_of_mem h0m]
        simp only [Int.card_Icc]; omega
      exact_mod_cast h1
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
    have hβ23 : |β d₂ * β d₃| ≤ M_β ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul (hβ_bd d₂ hd₂) (hβ_bd d₃ hd₃) (abs_nonneg _) hMβ).trans_eq (by ring)
    dsimp [pairTerm]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ))]
    have hsum_H :
        ‖∑ h ∈ Hset_fn d₂ d₃, ∑ r₁ ∈ Ip, ∑ d₁ ∈ D1_filt d₂ d₃, d1Term d₂ d₃ h r₁ d₁‖ ≤
        (2 * (H : ℝ)) * B_h := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hper_h).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard_H hBh_nn
    calc |β d₂ * β d₃| *
          (((L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ)) *
            ‖∑ h ∈ Hset_fn d₂ d₃, ∑ r₁ ∈ Ip, ∑ d₁ ∈ D1_filt d₂ d₃, d1Term d₂ d₃ h r₁ d₁‖)
        ≤ M_β ^ 2 * (((L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ)) * ((2 * (H : ℝ)) * B_h)) :=
          mul_le_mul hβ23 (mul_le_mul_of_nonneg_left hsum_H (by positivity))
            (by positivity) (by positivity)
      _ = M_β ^ 2 * ((((L_Q : ℝ) / ((D₁ * mL_fn d₂ d₃ : ℕ) : ℝ)) * (2 * (H : ℝ))) * B_h) := by ring
      _ ≤ M_β ^ 2 * ((6 * X_scale) * B_h) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLH_6 hBh_nn) (sq_nonneg M_β)
      _ = K_pair := by dsimp [K_pair, B_h]; ring
  have hcard_S2 : (S₂.card : ℝ) ≤ (B : ℝ) := by
    have h1 : S₂.card ≤ B :=
      (Finset.card_le_card hS₂_sub).trans
        ((Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc]))
    exact_mod_cast h1
  refine (norm_sum_le _ _).trans ?_
  have hper_d2 : ∀ d₂ ∈ S₂, ‖∑ d₃ ∈ S₂, pairTerm d₂ d₃‖ ≤ (B : ℝ) * K_pair := by
    intro d₂ hd₂
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (hper_d23 d₂ hd₂)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard_S2 hKpair_nn
  refine (Finset.sum_le_sum hper_d2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (S₂.card : ℝ) * ((B : ℝ) * K_pair)
      ≤ (B : ℝ) * ((B : ℝ) * K_pair) :=
        mul_le_mul_of_nonneg_right hcard_S2 (mul_nonneg (Nat.cast_nonneg _) hKpair_nn)
    _ ≤ 1200 * C_sm * M_β ^ 2 * M_τ1 * X_scale ^ 3 * W_osc ^ 2 *
          (B : ℝ) ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
          (2 * Real.log (R₂ : ℝ) + 6) := by
        dsimp [K_pair]
        have hbase_nn : 0 ≤ C_sm * M_β ^ 2 * M_τ1 * X_scale ^ 3 * W_osc ^ 2 *
            (B : ℝ) ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
            (2 * Real.log (R₂ : ℝ) + 6) := by positivity
        nlinarith

end WeakChen17693
