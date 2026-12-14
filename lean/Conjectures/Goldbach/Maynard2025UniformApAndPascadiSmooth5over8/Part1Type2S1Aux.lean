import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1Type2S1Core

/-!
`Part1Type2S1Aux`: Definitions, arithmetic helpers, and `S₃`/`S₂` error bounds
for Part 1 Type II Stage 1 (`Part1Type2S1`).
-/

namespace MaynardPascadi.Part1Type2S1

open Finset Filter MeasureTheory Set Real Complex
open scoped ContDiff SchwartzMap FourierTransform BigOperators Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Stage1A
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part1Type1
open MaynardPascadi.Part1Type2S1Core

noncomputable section
/-- Stage-1 truncated oscillatory sum for dyadic `g ∈ Ico G (2 * G)` and `1 ≤ |h| ≤ H_G`. -/
def type2S1OscBlock (D_set N_set : Finset ℕ) (R_set : ℕ → Finset ℕ)
    (β : ℕ → ℂ) (a : ℕ → ℕ → ℤ) (c : ℕ → ℕ → ℂ)
    (M : ℝ) (G H_G : ℕ) : ℂ :=
  ∑ d ∈ D_set,
    ∑ g ∈ Finset.Ico G (2 * G),
      ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => g ∣ r₁),
        ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g),
          let s₁ := r₁ / g
          let s₂ := r₂ / g
          let W := d * g * s₁ * s₂
          c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) *
            ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
              ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                β n₁ * starRingEnd ℂ (β n₂) *
                  ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
                      (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                        type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                        type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h)

/-! ### 1. Squarefree gcd/totient arithmetic and helper bounds -/

theorem coprime_sqf_decomp {d r₁ r₂ : ℕ}
    (_hd : 1 ≤ d) (hr1 : 1 ≤ r₁) (hr2 : 1 ≤ r₂)
    (hsq1 : Squarefree r₁) (hsq2 : Squarefree r₂)
    (hdr1 : d.Coprime r₁) (hdr2 : d.Coprime r₂) :
    let g := Nat.gcd r₁ r₂
    let s₁ := r₁ / g
    let s₂ := r₂ / g
    1 ≤ g ∧ 1 ≤ s₁ ∧ 1 ≤ s₂ ∧ g * s₁ = r₁ ∧ g * s₂ = r₂ ∧
    (d * g).Coprime s₁ ∧ (d * g).Coprime s₂ ∧ s₁.Coprime s₂ ∧
    Nat.totient (d * g * s₁ * s₂) = Nat.totient (d * g) * Nat.totient s₁ * Nat.totient s₂ ∧
    Nat.totient (d * r₁) = Nat.totient (d * g) * Nat.totient s₁ ∧
    Nat.totient (d * r₂) = Nat.totient (d * g) * Nat.totient s₂ := by
  intro g s₁ s₂
  have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left r₂ hr1
  have hgs1 : g * s₁ = r₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ r₂)
  have hgs2 : g * s₂ = r₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right r₁ r₂)
  have hs1 : 1 ≤ s₁ := Nat.div_pos (Nat.le_of_dvd hr1 (Nat.gcd_dvd_left r₁ r₂)) hg
  have hs2 : 1 ≤ s₂ := Nat.div_pos (Nat.le_of_dvd hr2 (Nat.gcd_dvd_right r₁ r₂)) hg
  have hcop_gs1 : g.Coprime s₁ := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpp : p * p ∣ r₁ := by
      rw [← hgs1]; exact mul_dvd_mul (hpg.trans (Nat.gcd_dvd_left g s₁)) (hpg.trans (Nat.gcd_dvd_right g s₁))
    exact hp.not_isUnit (hsq1 p hpp)
  have hcop_gs2 : g.Coprime s₂ := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpp : p * p ∣ r₂ := by
      rw [← hgs2]; exact mul_dvd_mul (hpg.trans (Nat.gcd_dvd_left g s₂)) (hpg.trans (Nat.gcd_dvd_right g s₂))
    exact hp.not_isUnit (hsq2 p hpp)
  have hcop_s1s2 : s₁.Coprime s₂ := Nat.coprime_div_gcd_div_gcd hg
  have hcop_ds1 : d.Coprime s₁ := hdr1.coprime_dvd_right ⟨g, by rw [mul_comm, hgs1]⟩
  have hcop_ds2 : d.Coprime s₂ := hdr2.coprime_dvd_right ⟨g, by rw [mul_comm, hgs2]⟩
  have hdg_s1 : (d * g).Coprime s₁ := hcop_ds1.mul_left hcop_gs1
  have hdg_s2 : (d * g).Coprime s₂ := hcop_ds2.mul_left hcop_gs2
  have htotW : Nat.totient (d * g * s₁ * s₂) = Nat.totient (d * g) * Nat.totient s₁ * Nat.totient s₂ := by
    rw [Nat.totient_mul (hdg_s2.mul_left hcop_s1s2), Nat.totient_mul hdg_s1]
  have htot1 : Nat.totient (d * r₁) = Nat.totient (d * g) * Nat.totient s₁ := by
    rw [← hgs1, ← mul_assoc, Nat.totient_mul hdg_s1]
  have htot2 : Nat.totient (d * r₂) = Nat.totient (d * g) * Nat.totient s₂ := by
    rw [← hgs2, ← mul_assoc, Nat.totient_mul hdg_s2]
  exact ⟨hg, hs1, hs2, hgs1, hgs2, hdg_s1, hdg_s2, hcop_s1s2, htotW, htot1, htot2⟩

theorem sum_inv_W_le {D R : ℕ} {D_q : ℝ} {D_set : Finset ℕ} {R_set : ℕ → Finset ℕ}
    (hD : 1 ≤ D) (hR : 1 ≤ R) (hDq : 1 ≤ D_q)
    (hDsub : D_set ⊆ Finset.Icc D (2 * D))
    (hRsub : ∀ d ∈ D_set, R_set d ⊆ (Finset.Icc R (2 * R)).filter (fun r : ℕ => Squarefree r ∧ d.Coprime r))
    (hτR : ∀ d ∈ D_set, ∀ r ∈ R_set d, (r.divisors.card : ℝ) ≤ D_q) :
    (∑ d ∈ D_set, ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
      1 / ((d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂) : ℕ) : ℝ)) ≤
    8 * D_q := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hDcard : (D_set.card : ℝ) ≤ 2 * (D : ℝ) := by
    have : D_set.card ≤ 2 * D := (Finset.card_le_card hDsub).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast this
  have hper_d : ∀ d ∈ D_set,
      (∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
        1 / ((d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂) : ℕ) : ℝ)) ≤
      4 * D_q / (D : ℝ) := by
    intro d hd
    have hdI := Finset.mem_Icc.mp (hDsub hd)
    have hd1 : 1 ≤ d := by omega
    rw [Finset.sum_comm]
    have hper_r2 : ∀ r₂ ∈ R_set d,
        (∑ r₁ ∈ R_set d,
          1 / ((d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂) : ℕ) : ℝ)) ≤
        2 * D_q / ((D : ℝ) * (R : ℝ)) := by
      intro r₂ hr₂
      have hr2I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hr₂)).1
      have hr2_pos : 1 ≤ r₂ := by omega
      have hmaps : ∀ r₁ ∈ R_set d, Nat.gcd r₁ r₂ ∈ r₂.divisors := fun r₁ _ =>
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right r₁ r₂, by omega⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hper_g : ∀ g ∈ r₂.divisors,
          (∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
            1 / ((d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂) : ℕ) : ℝ)) ≤
          2 / ((D : ℝ) * (R : ℝ)) := by
        intro g hg
        have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
        have hg_dvd : g ∣ r₂ := Nat.dvd_of_mem_divisors hg
        have hcard_f : (((R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g)).card : ℝ) ≤ 2 * (R : ℝ) / (g : ℝ) := by
          have hsub : (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g) ⊆
              (Finset.Icc 1 (2 * R / g)).image (fun k => g * k) := by
            intro r₁ hr₁
            obtain ⟨hr1m, hg_eq⟩ := Finset.mem_filter.mp hr₁
            have hr1I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hr1m)).1
            have hgr1 : g ∣ r₁ := hg_eq ▸ Nat.gcd_dvd_left r₁ r₂
            refine Finset.mem_image.mpr ⟨r₁ / g, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel' hgr1⟩
            · exact Nat.div_pos (Nat.le_of_dvd (by omega) hgr1) hg1
            · exact (Nat.le_div_iff_mul_le hg1).mpr (by rw [mul_comm, Nat.mul_div_cancel' hgr1]; exact hr1I.2)
          have hcN : ((R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g)).card ≤ 2 * R / g :=
            (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel]))
          exact (by exact_mod_cast hcN : _ ≤ ((2 * R / g : ℕ) : ℝ)).trans
            (by simpa [Nat.cast_mul] using (Nat.cast_div_le (m := 2 * R) (n := g) (α := ℝ)))
        calc ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
              1 / ((d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂) : ℕ) : ℝ)
            ≤ ∑ _r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
                ((g : ℝ) / ((D : ℝ) * (R : ℝ) ^ 2)) := by
              refine Finset.sum_le_sum fun r₁ hr₁ => ?_
              obtain ⟨hr1m, hg_eq⟩ := Finset.mem_filter.mp hr₁
              have hr1I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hr1m)).1
              have hgr1 : g ∣ r₁ := hg_eq ▸ Nat.gcd_dvd_left r₁ r₂
              have hW_eq : (d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂) : ℕ) * g =
                  d * r₁ * r₂ := by
                rw [hg_eq]
                calc d * g * (r₁ / g) * (r₂ / g) * g
                    = d * (g * (r₁ / g)) * (g * (r₂ / g)) := by ring
                  _ = d * r₁ * r₂ := by rw [Nat.mul_div_cancel' hgr1, Nat.mul_div_cancel' hg_dvd]
              have hW_ge : (D : ℝ) * (R : ℝ) ^ 2 / (g : ℝ) ≤
                  ((d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂) : ℕ) : ℝ) := by
                rw [div_le_iff₀ (Nat.cast_pos.mpr hg1)]
                have hcast : ((d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂) : ℕ) : ℝ) * (g : ℝ) =
                    (d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ) := by exact_mod_cast hW_eq
                rw [hcast]
                have h1 : (D : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdI.1
                have h2 : (R : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hr1I.1
                have h3 : (R : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast hr2I.1
                calc (D : ℝ) * (R : ℝ) ^ 2 = (D : ℝ) * (R : ℝ) * (R : ℝ) := by ring
                  _ ≤ (d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ) :=
                      mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
              calc 1 / ((d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂) : ℕ) : ℝ)
                  ≤ 1 / ((D : ℝ) * (R : ℝ) ^ 2 / (g : ℝ)) :=
                    one_div_le_one_div_of_le (by positivity) hW_ge
                _ = (g : ℝ) / ((D : ℝ) * (R : ℝ) ^ 2) := by rw [one_div_div]
          _ = (((R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g)).card : ℝ) * ((g : ℝ) / ((D : ℝ) * (R : ℝ) ^ 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (R : ℝ) / (g : ℝ)) * ((g : ℝ) / ((D : ℝ) * (R : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right hcard_f (by positivity)
          _ = 2 / ((D : ℝ) * (R : ℝ)) := by
              have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg1
              field_simp [hDpos.ne', hRpos.ne', hgR.ne']
      calc ∑ g ∈ r₂.divisors, _ ≤ ∑ _g ∈ r₂.divisors, (2 / ((D : ℝ) * (R : ℝ))) := Finset.sum_le_sum hper_g
        _ = (r₂.divisors.card : ℝ) * (2 / ((D : ℝ) * (R : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ D_q * (2 / ((D : ℝ) * (R : ℝ))) := mul_le_mul_of_nonneg_right (hτR d hd r₂ hr₂) (by positivity)
        _ = 2 * D_q / ((D : ℝ) * (R : ℝ)) := by ring
    have hRcard : ((R_set d).card : ℝ) ≤ 2 * (R : ℝ) := by
      have h1 : (R_set d).card ≤ 2 * R :=
        (Finset.card_le_card ((hRsub d hd).trans (Finset.filter_subset _ _))).trans (by rw [Nat.card_Icc]; omega)
      exact_mod_cast h1
    calc ∑ r₂ ∈ R_set d, _ ≤ ∑ _r₂ ∈ R_set d, (2 * D_q / ((D : ℝ) * (R : ℝ))) := Finset.sum_le_sum hper_r2
      _ = ((R_set d).card : ℝ) * (2 * D_q / ((D : ℝ) * (R : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (R : ℝ)) * (2 * D_q / ((D : ℝ) * (R : ℝ))) := mul_le_mul_of_nonneg_right hRcard (by positivity)
      _ = 4 * D_q / (D : ℝ) := by field_simp [hDpos.ne', hRpos.ne']; ring
  calc ∑ d ∈ D_set, _ ≤ ∑ _d ∈ D_set, (4 * D_q / (D : ℝ)) := Finset.sum_le_sum hper_d
    _ = (D_set.card : ℝ) * (4 * D_q / (D : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (D : ℝ)) * (4 * D_q / (D : ℝ)) := mul_le_mul_of_nonneg_right hDcard (by positivity)
    _ = 8 * D_q := by field_simp [hDpos.ne']; ring

theorem char_inv_apply_eq_conj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ZMod q) :
    χ⁻¹ x = starRingEnd ℂ (χ x) := by
  by_cases hx : IsUnit x
  · have h1 : χ⁻¹ x * χ x = 1 := by
      have := congrFun (congrArg DFunLike.coe (inv_mul_cancel χ)) x
      rw [MulChar.mul_apply, MulChar.one_apply hx] at this
      exact this
    have hnorm : ‖χ x‖ = 1 := by
      have hu : IsUnit (χ x) := hx.map χ
      obtain ⟨u, rfl⟩ := hx
      have hpow : (χ (u : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
      have hnp : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
        rw [← norm_pow, hpow, norm_one]
      have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
      have hge0 : 0 ≤ ‖χ (u : ZMod q)‖ := norm_nonneg _
      exact (pow_eq_one_iff_of_nonneg hge0 hpos.ne').mp hnp
    have h2 : starRingEnd ℂ (χ x) * χ x = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
    have hne : χ x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hnorm; norm_num at hnorm
    exact mul_right_cancel₀ hne (h1.trans h2.symm)
  · rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit _ hx, map_zero]

/-- Character orthogonality for the linear congruence `a₁ * n₂ ≡ a₂ * n₁ (mod q)` on units mod `q`. -/
theorem indicator_lin_cong_eq_char_sum {q : ℕ} [NeZero q] {n₁ n₂ : ℕ} {a₁ a₂ : ℤ}
    (hn1 : n₁.Coprime q) (hn2 : n₂.Coprime q) (ha1 : a₁.natAbs.Coprime q) (ha2 : a₂.natAbs.Coprime q) :
    (if (q : ℤ) ∣ (a₁ * (n₂ : ℤ) - a₂ * (n₁ : ℤ)) then (1 : ℂ) else 0) =
      (((1 / (Nat.totient q : ℝ) : ℝ) : ℂ)) *
        (1 + ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          χ (a₁ : ZMod q) * starRingEnd ℂ (χ (a₂ : ZMod q)) *
            starRingEnd ℂ (χ (n₁ : ZMod q)) * χ (n₂ : ZMod q)) := by
  have hphi_ne : (Nat.totient q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have ha1U : IsUnit (a₁ : ZMod q) := isUnit_intCast_zmod_of_coprime ha1.symm
  have ha2U : IsUnit (a₂ : ZMod q) := isUnit_intCast_zmod_of_coprime ha2.symm
  have hn1U : IsUnit (n₁ : ZMod q) := (ZMod.isUnit_iff_coprime n₁ q).mpr hn1
  have hn2U : IsUnit (n₂ : ZMod q) := (ZMod.isUnit_iff_coprime n₂ q).mpr hn2
  have ha2n1U : IsUnit ((a₂ : ZMod q) * (n₁ : ZMod q)) := ha2U.mul hn1U
  have horth := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) ha2n1U ((a₁ : ZMod q) * (n₂ : ZMod q))
  have hterm_eq : ∀ χ : DirichletCharacter ℂ q,
      χ (((a₂ : ZMod q) * (n₁ : ZMod q))⁻¹) * χ ((a₁ : ZMod q) * (n₂ : ZMod q)) =
      χ (a₁ : ZMod q) * starRingEnd ℂ (χ (a₂ : ZMod q)) *
        starRingEnd ℂ (χ (n₁ : ZMod q)) * χ (n₂ : ZMod q) := by
    intro χ
    have hinv_z : ∀ y : ZMod q, IsUnit y → χ (y⁻¹) = starRingEnd ℂ (χ y) := fun y hy => by
      have h1 : χ (y⁻¹) * χ y = 1 := by
        rw [← map_mul, ZMod.inv_mul_of_unit _ hy, map_one]
      have h2 : χ⁻¹ y * χ y = 1 := by
        have := congrFun (congrArg DFunLike.coe (inv_mul_cancel χ)) y
        rw [MulChar.mul_apply, MulChar.one_apply hy] at this
        exact this
      have hne : χ y ≠ 0 := by
        intro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
      rw [← char_inv_apply_eq_conj]; exact mul_right_cancel₀ hne (h1.trans h2.symm)
    rw [map_mul, hinv_z _ ha2n1U, map_mul, map_mul]; ring
  have hsum_all : (∑ χ : DirichletCharacter ℂ q,
        χ (a₁ : ZMod q) * starRingEnd ℂ (χ (a₂ : ZMod q)) *
          starRingEnd ℂ (χ (n₁ : ZMod q)) * χ (n₂ : ZMod q)) =
      if (a₂ : ZMod q) * (n₁ : ZMod q) = (a₁ : ZMod q) * (n₂ : ZMod q) then (Nat.totient q : ℂ) else 0 := by
    rw [← horth]; exact Finset.sum_congr rfl fun χ _ => (hterm_eq χ).symm
  have hsplit : (∑ χ : DirichletCharacter ℂ q,
        χ (a₁ : ZMod q) * starRingEnd ℂ (χ (a₂ : ZMod q)) *
          starRingEnd ℂ (χ (n₁ : ZMod q)) * χ (n₂ : ZMod q)) =
      1 + ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        χ (a₁ : ZMod q) * starRingEnd ℂ (χ (a₂ : ZMod q)) *
          starRingEnd ℂ (χ (n₁ : ZMod q)) * χ (n₂ : ZMod q) := by
    have h1 : (1 : DirichletCharacter ℂ q) (a₁ : ZMod q) *
        starRingEnd ℂ ((1 : DirichletCharacter ℂ q) (a₂ : ZMod q)) *
        starRingEnd ℂ ((1 : DirichletCharacter ℂ q) (n₁ : ZMod q)) *
        (1 : DirichletCharacter ℂ q) (n₂ : ZMod q) = 1 := by
      simp [MulChar.one_apply ha1U, MulChar.one_apply ha2U, MulChar.one_apply hn1U, MulChar.one_apply hn2U]
    have herase : (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1) =
        (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1 := by
      ext χ; simp [Finset.mem_filter, Finset.mem_erase]
    rw [herase, ← h1]
    exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ _)).symm
  rw [← hsplit, hsum_all]
  have hiff : ((q : ℤ) ∣ (a₁ * (n₂ : ℤ) - a₂ * (n₁ : ℤ))) ↔
      (a₂ : ZMod q) * (n₁ : ZMod q) = (a₁ : ZMod q) * (n₂ : ZMod q) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [sub_eq_zero, eq_comm]
  have hcast_inv : (((1 / (Nat.totient q : ℝ) : ℝ) : ℂ)) = (Nat.totient q : ℂ)⁻¹ := by
    push_cast; rw [one_div]
  rw [hcast_inv]
  by_cases hdv : (q : ℤ) ∣ (a₁ * (n₂ : ℤ) - a₂ * (n₁ : ℤ))
  · rw [ite_eq_left hdv, ite_eq_left (hiff.mp hdv), inv_mul_cancel₀ hphi_ne]
  · rw [ite_eq_right hdv, ite_eq_right (mt hiff.mpr hdv), mul_zero]

/-- Count of pairs `(n₁, n₂) ∈ N_set ×ˢ N_set` solving `a₁ n₂ ≡ a₂ n₁ (mod q)` with `¬ n₁.Coprime s`
(when `N_set` is `P₀`-rough and `a₁.natAbs.Coprime q`): at most `τ(s) * (2 N / P₀) * (2 N / q + 1)`. -/
theorem card_bad_pair_cong_le {N_set : Finset ℕ} {N : ℝ} {P₀ q s : ℕ} {a₁ a₂ : ℤ}
    (hN : 1 ≤ N) (hP0 : 2 ≤ P₀) (hq : 1 ≤ q) (hs : 1 ≤ s)
    (ha1 : a₁.natAbs.Coprime q)
    (hNset : ∀ n ∈ N_set, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N)
    (hNrough : ∀ n ∈ N_set, ∀ p ∈ n.primeFactors, P₀ ≤ p) :
    (((N_set.filter (fun n₁ : ℕ => ¬ n₁.Coprime s) ×ˢ N_set).filter
        (fun nn : ℕ × ℕ => (q : ℤ) ∣ (a₁ * (nn.2 : ℤ) - a₂ * (nn.1 : ℤ)))).card : ℝ) ≤
      (s.divisors.card : ℝ) * (2 * N / (P₀ : ℝ)) * (2 * N / (q : ℝ) + 1) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  -- Express card as `∑ n₁ ∈ N_set.filter (¬ Coprime s), #{n₂ ∈ N_set : q ∣ a₁ n₂ - a₂ n₁}`
  have hsum_eq : (((N_set.filter (fun n₁ : ℕ => ¬ n₁.Coprime s) ×ˢ N_set).filter
        (fun nn : ℕ × ℕ => (q : ℤ) ∣ (a₁ * (nn.2 : ℤ) - a₂ * (nn.1 : ℤ)))).card : ℝ) =
      ∑ n₁ ∈ N_set.filter (fun n₁ : ℕ => ¬ n₁.Coprime s),
        ((N_set.filter (fun n₂ : ℕ => (q : ℤ) ∣ (a₁ * (n₂ : ℤ) - a₂ * (n₁ : ℤ)))).card : ℝ) := by
    have hN_eq : ((N_set.filter (fun n₁ : ℕ => ¬ n₁.Coprime s) ×ˢ N_set).filter
          (fun nn : ℕ × ℕ => (q : ℤ) ∣ (a₁ * (nn.2 : ℤ) - a₂ * (nn.1 : ℤ)))).card =
        ∑ n₁ ∈ N_set.filter (fun n₁ : ℕ => ¬ n₁.Coprime s),
          (N_set.filter (fun n₂ : ℕ => (q : ℤ) ∣ (a₁ * (n₂ : ℤ) - a₂ * (n₁ : ℤ)))).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun n₁ _ => (Finset.card_filter _ _).symm
    exact_mod_cast hN_eq
  rw [hsum_eq]
  have hper_n1 : ∀ n₁ ∈ N_set.filter (fun n₁ : ℕ => ¬ n₁.Coprime s),
      ((N_set.filter (fun n₂ : ℕ => (q : ℤ) ∣ (a₁ * (n₂ : ℤ) - a₂ * (n₁ : ℤ)))).card : ℝ) ≤
      2 * N / (q : ℝ) + 1 := by
    intro n₁ _
    let : NeZero q := ⟨by omega⟩
    have ha1U : IsUnit (a₁ : ZMod q) := isUnit_intCast_zmod_of_coprime ha1.symm
    have hsub_Z : (N_set.filter (fun n₂ : ℕ => (q : ℤ) ∣ (a₁ * (n₂ : ℤ) - a₂ * (n₁ : ℤ)))).image (fun n₂ : ℕ => (n₂ : ℤ)) ⊆
        (Finset.Icc (-(⌊2 * N⌋₊ : ℤ)) (⌊2 * N⌋₊ : ℤ)).filter
          (fun z : ℤ => (q : ℤ) ∣ (a₁ * z - a₂ * (n₁ : ℤ))) := by
      intro z hz
      obtain ⟨n₂, hn₂, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hn2N, hdvd⟩ := Finset.mem_filter.mp hn₂
      have hn2_le : n₂ ≤ ⌊2 * N⌋₊ := Nat.le_floor (hNset n₂ hn2N).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hdvd⟩
    -- Even sharper: `n₂ ∈ Icc 1 ⌊2 N⌋₊` has a unique residue mod `q`, so `≤ ⌊2 N⌋₊ / q + 1`!
    set r₀ : ℕ := ((a₂ : ZMod q) * (n₁ : ZMod q) * (a₁ : ZMod q)⁻¹).val
    have hsub_nat : N_set.filter (fun n₂ : ℕ => (q : ℤ) ∣ (a₁ * (n₂ : ℤ) - a₂ * (n₁ : ℤ))) ⊆
        (Finset.Icc 0 (⌊2 * N⌋₊ / q)).image (fun k => r₀ + q * k) := by
      intro n₂ hn₂
      obtain ⟨hn2N, hdvd⟩ := Finset.mem_filter.mp hn₂
      have hn2_le : n₂ ≤ ⌊2 * N⌋₊ := Nat.le_floor (hNset n₂ hn2N).2
      have hmod_z : (n₂ : ZMod q) = (r₀ : ZMod q) := by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd
        push_cast at h0
        have heq := sub_eq_zero.mp h0
        have hmul := congrArg (· * (a₁ : ZMod q)⁻¹) heq
        have hinv : (a₁ : ZMod q) * (a₁ : ZMod q)⁻¹ = 1 := ZMod.mul_inv_of_unit _ ha1U
        have hL : (a₁ : ZMod q) * (n₂ : ZMod q) * (a₁ : ZMod q)⁻¹ = (n₂ : ZMod q) := by
          calc _ = (a₁ : ZMod q) * (a₁ : ZMod q)⁻¹ * (n₂ : ZMod q) := by ring
            _ = (n₂ : ZMod q) := by rw [hinv, one_mul]
        rw [hL] at hmul
        dsimp only [r₀]; rwa [ZMod.natCast_zmod_val]
      have hmod : n₂ % q = r₀ % q := (ZMod.natCast_eq_natCast_iff _ _ _).mp hmod_z
      have hr0_lt : r₀ < q := ZMod.val_lt _
      have hr0_mod : r₀ % q = r₀ := Nat.mod_eq_of_lt hr0_lt
      have hn2_mod : n₂ % q = r₀ := hmod.trans hr0_mod
      have hdiv_eq : r₀ + q * (n₂ / q) = n₂ := by
        rw [← hn2_mod, add_comm]; exact Nat.div_add_mod n₂ q
      refine Finset.mem_image.mpr ⟨n₂ / q, Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right hn2_le⟩, hdiv_eq⟩
    have hcN : (N_set.filter (fun n₂ : ℕ => (q : ℤ) ∣ (a₁ * (n₂ : ℤ) - a₂ * (n₁ : ℤ)))).card ≤ ⌊2 * N⌋₊ / q + 1 := by
      have hcard_Icc : (Finset.Icc 0 (⌊2 * N⌋₊ / q)).card = ⌊2 * N⌋₊ / q + 1 := by
        rw [Nat.card_Icc, Nat.sub_zero]
      exact (Finset.card_le_card hsub_nat).trans (Finset.card_image_le.trans_eq hcard_Icc)
    calc ((N_set.filter (fun n₂ : ℕ => (q : ℤ) ∣ (a₁ * (n₂ : ℤ) - a₂ * (n₁ : ℤ)))).card : ℝ)
        ≤ ((⌊2 * N⌋₊ / q : ℕ) : ℝ) + 1 := by exact_mod_cast hcN
      _ ≤ (⌊2 * N⌋₊ : ℝ) / (q : ℝ) + 1 := by linarith [Nat.cast_div_le (m := ⌊2 * N⌋₊) (n := q) (α := ℝ)]
      _ ≤ 2 * N / (q : ℝ) + 1 := by
          have := div_le_div_of_nonneg_right (Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * N)) hqpos.le
          linarith only [this]
  calc ∑ n₁ ∈ N_set.filter (fun n₁ : ℕ => ¬ n₁.Coprime s), _
      ≤ ∑ _n₁ ∈ N_set.filter (fun n₁ : ℕ => ¬ n₁.Coprime s), (2 * N / (q : ℝ) + 1) :=
        Finset.sum_le_sum hper_n1
    _ = ((N_set.filter (fun n₁ : ℕ => ¬ n₁.Coprime s)).card : ℝ) * (2 * N / (q : ℝ) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((s.divisors.card : ℝ) * (2 * N / (P₀ : ℝ))) * (2 * N / (q : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (card_Nset_not_coprime_le hN hP0 hs hNset hNrough) (by positivity)


/-- Coprime `N_set` sum `N_sum d r`. -/
def type2S1Nsum (N_set : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) : ℂ :=
  ∑ n ∈ N_set.filter (fun n : ℕ => n.Coprime q), β n

/-- Stage-1 expanded `S₁` sum. -/
def type2S1Sum1 (D_set N_set : Finset ℕ) (R_set : ℕ → Finset ℕ)
    (β : ℕ → ℂ) (a : ℕ → ℕ → ℤ) (c : ℕ → ℕ → ℂ) (M : ℝ) (M_cap : ℕ) : ℂ :=
  ∑ d ∈ D_set, ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
    let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
    c d r₁ * starRingEnd ℂ (c d r₂) *
      ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
        ∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₂)),
          β n₁ * starRingEnd ℂ (β n₂) *
            ∑ m ∈ Finset.Icc 1 M_cap,
              if m.Coprime W ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) ∧
                  ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂) then
                ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ)
              else 0

/-- Stage-1 expanded `S₂` sum. -/
def type2S1Sum2 (D_set N_set : Finset ℕ) (R_set : ℕ → Finset ℕ)
    (β : ℕ → ℂ) (a : ℕ → ℕ → ℤ) (c : ℕ → ℕ → ℂ) (M : ℝ) (M_cap : ℕ) : ℂ :=
  ∑ d ∈ D_set, ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
    let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
    c d r₁ * starRingEnd ℂ (c d r₂) * (((1 / (Nat.totient (d * r₂) : ℝ) : ℝ) : ℂ)) *
      starRingEnd ℂ (type2S1Nsum N_set β (d * r₂)) *
      ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)), β n₁ *
        ∑ m ∈ Finset.Icc 1 M_cap,
          if m.Coprime W ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) then
            ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ)
          else 0

/-- Stage-1 expanded `S₃` sum. -/
def type2S1Sum3 (D_set N_set : Finset ℕ) (R_set : ℕ → Finset ℕ)
    (β : ℕ → ℂ) (c : ℕ → ℕ → ℂ) (M : ℝ) (M_cap : ℕ) : ℂ :=
  ∑ d ∈ D_set, ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
    let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
    c d r₁ * starRingEnd ℂ (c d r₂) *
      (((1 / ((Nat.totient (d * r₁) : ℝ) * (Nat.totient (d * r₂) : ℝ)) : ℝ) : ℂ)) *
      type2S1Nsum N_set β (d * r₁) * starRingEnd ℂ (type2S1Nsum N_set β (d * r₂)) *
      ∑ m ∈ Finset.Icc 1 M_cap, if m.Coprime W then ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0

/-- Stage-1 main term `M₀`. -/
def type2S1Main0 (D_set N_set : Finset ℕ) (R_set : ℕ → Finset ℕ)
    (β : ℕ → ℂ) (c : ℕ → ℕ → ℂ) (M : ℝ) : ℂ :=
  ∑ d ∈ D_set, ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
    let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
    c d r₁ * starRingEnd ℂ (c d r₂) *
      (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
      type2S1Nsum N_set β (d * r₁) * starRingEnd ℂ (type2S1Nsum N_set β (d * r₂))

/-- Stage-1 `h = 0` term `S1_h0` of `S₁`. -/
def type2S1H0 (D_set N_set : Finset ℕ) (R_set : ℕ → Finset ℕ)
    (β : ℕ → ℂ) (a : ℕ → ℕ → ℤ) (c : ℕ → ℕ → ℂ) (M : ℝ) : ℂ :=
  ∑ d ∈ D_set, ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
    let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
    c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
      ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
        ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
            ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
          β n₁ * starRingEnd ℂ (β n₂)


/-- Stage-1 `S₃ - M₀` error bound via `poisson_coprime_sum_bound`. -/
theorem type2S1_s3_err {C_cop : ℝ} (hC_cop : 0 < C_cop)
    (hcop_pois : ∀ {M : ℝ} {q R_M : ℕ}, 0 < M → 1 ≤ q → ⌈3 * M⌉₊ ≤ R_M →
      ‖(∑ m ∈ Finset.Icc 1 R_M, if Nat.Coprime m q then ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
        (((M * (Nat.totient q : ℝ) / (q : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0‖ ≤
        C_cop * (q.divisors.card : ℝ))
    {D R : ℕ} {M N D_q : ℝ} {D_set N_set : Finset ℕ} {R_set : ℕ → Finset ℕ}
    {β : ℕ → ℂ} {a : ℕ → ℕ → ℤ} {c : ℕ → ℕ → ℂ}
    (hD : 1 ≤ D) (hR : 1 ≤ R) (hM : 1 ≤ M) (hN : 1 ≤ N) (hDq : 1 ≤ D_q)
    (hDsub : D_set ⊆ Finset.Icc D (2 * D))
    (hRsub : ∀ d ∈ D_set, R_set d ⊆ (Finset.Icc R (2 * R)).filter (fun r : ℕ => Squarefree r ∧ d.Coprime r))
    (hτD : ∀ d ∈ D_set, (d.divisors.card : ℝ) ≤ D_q)
    (hτR : ∀ d ∈ D_set, ∀ r ∈ R_set d, (r.divisors.card : ℝ) ≤ D_q)
    (hac : ∀ d ∈ D_set, ∀ r ∈ R_set d, (a d r).natAbs.Coprime (d * r) ∧ ‖c d r‖ ≤ 1)
    (hNset : ∀ n ∈ N_set, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ ‖β n‖ ≤ 1) :
    ‖type2S1Sum3 D_set N_set R_set β c M ⌈3 * M⌉₊ - type2S1Main0 D_set N_set R_set β c M‖ ≤
      32 * C_cop * N ^ 2 * D_q ^ 7 / (D : ℝ) := by
  set M_cap : ℕ := ⌈3 * M⌉₊

  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hMpos : (0 : ℝ) < M := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hDcard : (D_set.card : ℝ) ≤ 2 * (D : ℝ) := by
    have : D_set.card ≤ 2 * D := (Finset.card_le_card hDsub).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast this
  have hRcard : ∀ d ∈ D_set, ((R_set d).card : ℝ) ≤ 2 * (R : ℝ) := fun d hd => by
    have : (R_set d).card ≤ 2 * R :=
      (Finset.card_le_card ((hRsub d hd).trans (Finset.filter_subset _ _))).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast this
  have hNcard : (N_set.card : ℝ) ≤ 2 * N := by
    have hsub : N_set ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun n hn =>
      Finset.mem_Icc.mpr ⟨by have : (1 : ℝ) ≤ (n : ℝ) := hN.trans (hNset n hn).1; exact_mod_cast this,
        Nat.le_floor (hNset n hn).2.1⟩
    have hcN : N_set.card ≤ ⌊2 * N⌋₊ := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    exact (by exact_mod_cast hcN : (N_set.card : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  let N_sum : ℕ → ℕ → ℂ := fun d r => type2S1Nsum N_set β (d * r)
  have hN_sum_bd : ∀ d r, ‖N_sum d r‖ ≤ 2 * N := fun d r => by
    dsimp only [N_sum, type2S1Nsum]
    calc ‖∑ n ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r)), β n‖
        ≤ ∑ n ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r)), ‖β n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r)), (1 : ℝ) :=
          Finset.sum_le_sum fun n hn => (hNset n (Finset.mem_filter.mp hn).1).2.2
      _ = ((N_set.filter (fun n : ℕ => n.Coprime (d * r))).card : ℝ) := by simp
      _ ≤ (N_set.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      _ ≤ 2 * N := hNcard
  have hinv_tot_dr : ∀ d ∈ D_set, ∀ r ∈ R_set d,
      1 / (Nat.totient (d * r) : ℝ) ≤ D_q ^ 2 / ((D : ℝ) * (R : ℝ)) := fun d hd r hr => by
    have hdI := Finset.mem_Icc.mp (hDsub hd)
    have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hr)).1
    have hq1 : 1 ≤ d * r := Nat.mul_pos (by omega) (by omega)
    have h1 := div_totient_le_divisor_card hq1
    have hτdr : ((d * r).divisors.card : ℝ) ≤ D_q ^ 2 := by
      have hle : ((d * r).divisors.card : ℝ) ≤ (d.divisors.card : ℝ) * (r.divisors.card : ℝ) := by
        exact_mod_cast card_divisors_mul_le d r
      calc _ ≤ D_q * D_q := hle.trans (mul_le_mul (hτD d hd) (hτR d hd r hr) (Nat.cast_nonneg _) (by positivity))
        _ = D_q ^ 2 := by ring
    have hphi_pos : (0 : ℝ) < (Nat.totient (d * r) : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
    have hq_lo : (D : ℝ) * (R : ℝ) ≤ ((d * r : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact mul_le_mul (by exact_mod_cast hdI.1) (by exact_mod_cast hrI.1) (by positivity) (by positivity)
    rw [div_le_div_iff₀ hphi_pos (by positivity)]
    have h2 := (div_le_iff₀ hphi_pos).mp (h1.trans hτdr)
    linarith only [h2, hq_lo]

  have hgoal : ‖type2S1Sum3 D_set N_set R_set β c M M_cap - type2S1Main0 D_set N_set R_set β c M‖ ≤
      32 * C_cop * N ^ 2 * D_q ^ 7 / (D : ℝ) := by
    dsimp only [type2S1Sum3, type2S1Main0]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hper_d : ∀ d ∈ D_set,
        ‖(∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
            let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
            c d r₁ * starRingEnd ℂ (c d r₂) *
              (((1 / ((Nat.totient (d * r₁) : ℝ) * (Nat.totient (d * r₂) : ℝ)) : ℝ) : ℂ)) *
              N_sum d r₁ * starRingEnd ℂ (N_sum d r₂) *
              ∑ m ∈ Finset.Icc 1 M_cap, if m.Coprime W then ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
          (∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
            let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
            c d r₁ * starRingEnd ℂ (c d r₂) *
              (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
              N_sum d r₁ * starRingEnd ℂ (N_sum d r₂))‖ ≤
        16 * C_cop * N ^ 2 * D_q ^ 7 / (D : ℝ) ^ 2 := by
      intro d hd
      have hdI := Finset.mem_Icc.mp (hDsub hd)
      have hd1 : 1 ≤ d := by omega
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hper_r1 : ∀ r₁ ∈ R_set d,
          ‖(∑ r₂ ∈ R_set d,
              let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
              c d r₁ * starRingEnd ℂ (c d r₂) *
                (((1 / ((Nat.totient (d * r₁) : ℝ) * (Nat.totient (d * r₂) : ℝ)) : ℝ) : ℂ)) *
                N_sum d r₁ * starRingEnd ℂ (N_sum d r₂) *
                ∑ m ∈ Finset.Icc 1 M_cap, if m.Coprime W then ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
            (∑ r₂ ∈ R_set d,
              let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
              c d r₁ * starRingEnd ℂ (c d r₂) *
                (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                N_sum d r₁ * starRingEnd ℂ (N_sum d r₂))‖ ≤
          8 * C_cop * (R : ℝ) * N ^ 2 * D_q ^ 7 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2) := by
        intro r₁ hr₁
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        have hper_r2 : ∀ r₂ ∈ R_set d,
            ‖(let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
              c d r₁ * starRingEnd ℂ (c d r₂) *
                (((1 / ((Nat.totient (d * r₁) : ℝ) * (Nat.totient (d * r₂) : ℝ)) : ℝ) : ℂ)) *
                N_sum d r₁ * starRingEnd ℂ (N_sum d r₂) *
                ∑ m ∈ Finset.Icc 1 M_cap, if m.Coprime W then ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
             (let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
              c d r₁ * starRingEnd ℂ (c d r₂) *
                (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                N_sum d r₁ * starRingEnd ℂ (N_sum d r₂))‖ ≤
            4 * C_cop * N ^ 2 * D_q ^ 7 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2) := by
          intro r₂ hr₂
          obtain ⟨hr1I, hsq1, hdr1⟩ := Finset.mem_filter.mp (hRsub d hd hr₁)
          obtain ⟨hr2I, hsq2, hdr2⟩ := Finset.mem_filter.mp (hRsub d hd hr₂)
          have hr1_pos : 1 ≤ r₁ := by have := (Finset.mem_Icc.mp hr1I).1; omega
          have hr2_pos : 1 ≤ r₂ := by have := (Finset.mem_Icc.mp hr2I).1; omega
          have hdec := coprime_sqf_decomp hd1 hr1_pos hr2_pos hsq1 hsq2 hdr1 hdr2
          set g := Nat.gcd r₁ r₂; set s₁ := r₁ / g; set s₂ := r₂ / g; set W := d * g * s₁ * s₂
          have hW1 : 1 ≤ W := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd1 hdec.1) hdec.2.1) hdec.2.2.1
          have htot_rat : (1 / ((Nat.totient (d * r₁) : ℝ) * (Nat.totient (d * r₂) : ℝ))) *
              (M * (Nat.totient W : ℝ) / (W : ℝ)) = M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) := by
            have h1 : (Nat.totient W : ℝ) = (Nat.totient (d * g) : ℝ) * (Nat.totient s₁ : ℝ) * (Nat.totient s₂ : ℝ) := by
              exact_mod_cast hdec.2.2.2.2.2.2.2.2.1
            have h2 : (Nat.totient (d * r₁) : ℝ) = (Nat.totient (d * g) : ℝ) * (Nat.totient s₁ : ℝ) := by
              exact_mod_cast hdec.2.2.2.2.2.2.2.2.2.1
            have h3 : (Nat.totient (d * r₂) : ℝ) = (Nat.totient (d * g) : ℝ) * (Nat.totient s₂ : ℝ) := by
              exact_mod_cast hdec.2.2.2.2.2.2.2.2.2.2
            have hp0 : (0 : ℝ) < (Nat.totient (d * g) : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos hd1 hdec.1))
            have hp1 : (0 : ℝ) < (Nat.totient s₁ : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hdec.2.1)
            have hp2 : (0 : ℝ) < (Nat.totient s₂ : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hdec.2.2.1)
            have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW1
            rw [h1, h2, h3]; field_simp [hp0.ne', hp1.ne', hp2.ne', hWpos.ne']
          have hfac : c d r₁ * starRingEnd ℂ (c d r₂) *
                (((1 / ((Nat.totient (d * r₁) : ℝ) * (Nat.totient (d * r₂) : ℝ)) : ℝ) : ℂ)) *
                N_sum d r₁ * starRingEnd ℂ (N_sum d r₂) *
                (∑ m ∈ Finset.Icc 1 M_cap, if m.Coprime W then ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
              c d r₁ * starRingEnd ℂ (c d r₂) *
                (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                N_sum d r₁ * starRingEnd ℂ (N_sum d r₂) =
              (c d r₁ * starRingEnd ℂ (c d r₂) *
                (((1 / ((Nat.totient (d * r₁) : ℝ) * (Nat.totient (d * r₂) : ℝ)) : ℝ) : ℂ)) *
                N_sum d r₁ * starRingEnd ℂ (N_sum d r₂)) *
              ((∑ m ∈ Finset.Icc 1 M_cap, if m.Coprime W then ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
                (((M * (Nat.totient W : ℝ) / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0) := by
            have htotC : (((1 / ((Nat.totient (d * r₁) : ℝ) * (Nat.totient (d * r₂) : ℝ)) : ℝ) : ℂ)) *
                (((M * (Nat.totient W : ℝ) / (W : ℝ)) : ℝ) : ℂ) =
                (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) := by
              rw [← Complex.ofReal_mul, htot_rat]
            calc _ = (c d r₁ * starRingEnd ℂ (c d r₂) *
                    (((1 / ((Nat.totient (d * r₁) : ℝ) * (Nat.totient (d * r₂) : ℝ)) : ℝ) : ℂ)) *
                    N_sum d r₁ * starRingEnd ℂ (N_sum d r₂)) *
                  (∑ m ∈ Finset.Icc 1 M_cap, if m.Coprime W then ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
                  (c d r₁ * starRingEnd ℂ (c d r₂) * N_sum d r₁ * starRingEnd ℂ (N_sum d r₂)) *
                  ((((1 / ((Nat.totient (d * r₁) : ℝ) * (Nat.totient (d * r₂) : ℝ)) : ℝ) : ℂ)) *
                    (((M * (Nat.totient W : ℝ) / (W : ℝ)) : ℝ) : ℂ)) * 𝓕 (dispPhiS : ℝ → ℂ) 0 := by
                  rw [htotC]; ring
              _ = _ := by ring
          dsimp only; rw [hfac, norm_mul]
          have hpois := hcop_pois hMpos hW1 (le_rfl : ⌈3 * M⌉₊ ≤ M_cap)
          have hτW : (W.divisors.card : ℝ) ≤ D_q ^ 3 := by
            have hWdvd : W ∣ d * r₁ * r₂ := by
              refine ⟨g, ?_⟩
              calc d * r₁ * r₂ = d * (g * s₁) * (g * s₂) := by rw [hdec.2.2.2.1, hdec.2.2.2.2.1]
                _ = W * g := by dsimp only [W]; ring
            have h1 : W.divisors.card ≤ d.divisors.card * r₁.divisors.card * r₂.divisors.card := by
              calc W.divisors.card ≤ (d * r₁ * r₂).divisors.card :=
                    Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.mul_pos (Nat.mul_pos hd1 hr1_pos) hr2_pos).ne' hWdvd)
                _ ≤ (d * r₁).divisors.card * r₂.divisors.card := card_divisors_mul_le (d * r₁) r₂
                _ ≤ d.divisors.card * r₁.divisors.card * r₂.divisors.card :=
                    Nat.mul_le_mul_right _ (card_divisors_mul_le d r₁)
            have h1R : (W.divisors.card : ℝ) ≤ (d.divisors.card : ℝ) * (r₁.divisors.card : ℝ) * (r₂.divisors.card : ℝ) := by
              exact_mod_cast h1
            calc (W.divisors.card : ℝ) ≤ D_q * D_q * D_q :=
                  h1R.trans (mul_le_mul (mul_le_mul (hτD d hd) (hτR d hd r₁ hr₁) (Nat.cast_nonneg _) (by positivity))
                    (hτR d hd r₂ hr₂) (Nat.cast_nonneg _) (by positivity))
              _ = D_q ^ 3 := by ring
          have hcoef : ‖c d r₁ * starRingEnd ℂ (c d r₂) *
                (((1 / ((Nat.totient (d * r₁) : ℝ) * (Nat.totient (d * r₂) : ℝ)) : ℝ) : ℂ)) *
                N_sum d r₁ * starRingEnd ℂ (N_sum d r₂)‖ ≤
              4 * N ^ 2 * D_q ^ 4 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2) := by
            simp only [norm_mul, starRingEnd_apply, norm_star, Complex.norm_real,
              Real.norm_of_nonneg (by positivity : 0 ≤ 1 / ((Nat.totient (d * r₁) : ℝ) * (Nat.totient (d * r₂) : ℝ)))]
            have hc12 : ‖c d r₁‖ * ‖c d r₂‖ ≤ 1 :=
              (mul_le_mul (hac d hd r₁ hr₁).2 (hac d hd r₂ hr₂).2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
            have ht12 : 1 / ((Nat.totient (d * r₁) : ℝ) * (Nat.totient (d * r₂) : ℝ)) ≤
                D_q ^ 4 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2) := by
              calc _ = (1 / (Nat.totient (d * r₁) : ℝ)) * (1 / (Nat.totient (d * r₂) : ℝ)) := by ring
                _ ≤ (D_q ^ 2 / ((D : ℝ) * (R : ℝ))) * (D_q ^ 2 / ((D : ℝ) * (R : ℝ))) :=
                    mul_le_mul (hinv_tot_dr d hd r₁ hr₁) (hinv_tot_dr d hd r₂ hr₂) (by positivity) (by positivity)
                _ = D_q ^ 4 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2) := by ring
            have hN12 : ‖N_sum d r₁‖ * ‖N_sum d r₂‖ ≤ 4 * N ^ 2 := by
              calc _ ≤ (2 * N) * (2 * N) := mul_le_mul (hN_sum_bd d r₁) (hN_sum_bd d r₂) (norm_nonneg _) (by positivity)
                _ = 4 * N ^ 2 := by ring
            calc ‖c d r₁‖ * ‖c d r₂‖ * (1 / ((Nat.totient (d * r₁) : ℝ) * (Nat.totient (d * r₂) : ℝ))) *
                  ‖N_sum d r₁‖ * ‖N_sum d r₂‖
                = (‖c d r₁‖ * ‖c d r₂‖) * (1 / ((Nat.totient (d * r₁) : ℝ) * (Nat.totient (d * r₂) : ℝ))) *
                  (‖N_sum d r₁‖ * ‖N_sum d r₂‖) := by ring
              _ ≤ 1 * (D_q ^ 4 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2)) * (4 * N ^ 2) :=
                  mul_le_mul (mul_le_mul hc12 ht12 (by positivity) zero_le_one) hN12 (by positivity) (by positivity)
              _ = 4 * N ^ 2 * D_q ^ 4 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2) := by ring
          calc _ ≤ (4 * N ^ 2 * D_q ^ 4 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2)) * (C_cop * D_q ^ 3) :=
                mul_le_mul hcoef (hpois.trans (mul_le_mul_of_nonneg_left hτW hC_cop.le)) (norm_nonneg _) (by positivity)
            _ = 4 * C_cop * N ^ 2 * D_q ^ 7 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2) := by ring
        calc _ ≤ ∑ _r₂ ∈ R_set d, (4 * C_cop * N ^ 2 * D_q ^ 7 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2)) :=
              Finset.sum_le_sum hper_r2
          _ = ((R_set d).card : ℝ) * (4 * C_cop * N ^ 2 * D_q ^ 7 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (R : ℝ)) * (4 * C_cop * N ^ 2 * D_q ^ 7 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right (hRcard d hd) (by positivity)
          _ = 8 * C_cop * (R : ℝ) * N ^ 2 * D_q ^ 7 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2) := by ring
      calc _ ≤ ∑ _r₁ ∈ R_set d, (8 * C_cop * (R : ℝ) * N ^ 2 * D_q ^ 7 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2)) :=
            Finset.sum_le_sum hper_r1
        _ = ((R_set d).card : ℝ) * (8 * C_cop * (R : ℝ) * N ^ 2 * D_q ^ 7 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (R : ℝ)) * (8 * C_cop * (R : ℝ) * N ^ 2 * D_q ^ 7 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right (hRcard d hd) (by positivity)
        _ = 16 * C_cop * N ^ 2 * D_q ^ 7 / (D : ℝ) ^ 2 := by field_simp [hDpos.ne', hRpos.ne']; ring
    calc _ ≤ ∑ _d ∈ D_set, (16 * C_cop * N ^ 2 * D_q ^ 7 / (D : ℝ) ^ 2) := Finset.sum_le_sum hper_d
      _ = (D_set.card : ℝ) * (16 * C_cop * N ^ 2 * D_q ^ 7 / (D : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (D : ℝ)) * (16 * C_cop * N ^ 2 * D_q ^ 7 / (D : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hDcard (by positivity)
      _ = 32 * C_cop * N ^ 2 * D_q ^ 7 / (D : ℝ) := by field_simp [hDpos.ne']; ring
  -- Step 4: Bound `‖S₂ - M₀‖` via `type2_poisson_m_s2_bound`!
  exact hgoal

/-- Stage-1 `S₂ - M₀` error bound via `type2_poisson_m_s2_bound`. -/
theorem type2S1_s2_err {C_s2 : ℝ} (hC_s2 : 0 < C_s2)
    (hs2_pois : ∀ {q₁ s₂ M_cap n₁ : ℕ} {M : ℝ} {a₁ : ℤ},
      1 ≤ q₁ → 1 ≤ s₂ → q₁.Coprime s₂ → 0 < M → ⌈3 * M⌉₊ ≤ M_cap →
      n₁.Coprime q₁ → a₁.natAbs.Coprime q₁ →
      ‖(∑ m ∈ Finset.Icc 1 M_cap,
          if Nat.Coprime m (q₁ * s₂) ∧ (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a₁) then
            ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
        (((M * (Nat.totient s₂ : ℝ) / ((q₁ * s₂ : ℕ) : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0‖ ≤
        C_s2 * (s₂.divisors.card : ℝ))
    {D R : ℕ} {M N D_q : ℝ} {D_set N_set : Finset ℕ} {R_set : ℕ → Finset ℕ}
    {β : ℕ → ℂ} {a : ℕ → ℕ → ℤ} {c : ℕ → ℕ → ℂ}
    (hD : 1 ≤ D) (hR : 1 ≤ R) (hM : 1 ≤ M) (hN : 1 ≤ N) (hDq : 1 ≤ D_q)
    (hDsub : D_set ⊆ Finset.Icc D (2 * D))
    (hRsub : ∀ d ∈ D_set, R_set d ⊆ (Finset.Icc R (2 * R)).filter (fun r : ℕ => Squarefree r ∧ d.Coprime r))
    (hτD : ∀ d ∈ D_set, (d.divisors.card : ℝ) ≤ D_q)
    (hτR : ∀ d ∈ D_set, ∀ r ∈ R_set d, (r.divisors.card : ℝ) ≤ D_q)
    (hac : ∀ d ∈ D_set, ∀ r ∈ R_set d, (a d r).natAbs.Coprime (d * r) ∧ ‖c d r‖ ≤ 1)
    (hNset : ∀ n ∈ N_set, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ ‖β n‖ ≤ 1) :
    ‖type2S1Sum2 D_set N_set R_set β a c M ⌈3 * M⌉₊ - type2S1Main0 D_set N_set R_set β c M‖ ≤
      32 * C_s2 * (R : ℝ) * N ^ 2 * D_q ^ 3 := by
  set M_cap : ℕ := ⌈3 * M⌉₊

  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hMpos : (0 : ℝ) < M := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hDcard : (D_set.card : ℝ) ≤ 2 * (D : ℝ) := by
    have : D_set.card ≤ 2 * D := (Finset.card_le_card hDsub).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast this
  have hRcard : ∀ d ∈ D_set, ((R_set d).card : ℝ) ≤ 2 * (R : ℝ) := fun d hd => by
    have : (R_set d).card ≤ 2 * R :=
      (Finset.card_le_card ((hRsub d hd).trans (Finset.filter_subset _ _))).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast this
  have hNcard : (N_set.card : ℝ) ≤ 2 * N := by
    have hsub : N_set ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun n hn =>
      Finset.mem_Icc.mpr ⟨by have : (1 : ℝ) ≤ (n : ℝ) := hN.trans (hNset n hn).1; exact_mod_cast this,
        Nat.le_floor (hNset n hn).2.1⟩
    have hcN : N_set.card ≤ ⌊2 * N⌋₊ := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    exact (by exact_mod_cast hcN : (N_set.card : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  let N_sum : ℕ → ℕ → ℂ := fun d r => type2S1Nsum N_set β (d * r)
  have hN_sum_bd : ∀ d r, ‖N_sum d r‖ ≤ 2 * N := fun d r => by
    dsimp only [N_sum, type2S1Nsum]
    calc ‖∑ n ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r)), β n‖
        ≤ ∑ n ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r)), ‖β n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r)), (1 : ℝ) :=
          Finset.sum_le_sum fun n hn => (hNset n (Finset.mem_filter.mp hn).1).2.2
      _ = ((N_set.filter (fun n : ℕ => n.Coprime (d * r))).card : ℝ) := by simp
      _ ≤ (N_set.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      _ ≤ 2 * N := hNcard
  have hinv_tot_dr : ∀ d ∈ D_set, ∀ r ∈ R_set d,
      1 / (Nat.totient (d * r) : ℝ) ≤ D_q ^ 2 / ((D : ℝ) * (R : ℝ)) := fun d hd r hr => by
    have hdI := Finset.mem_Icc.mp (hDsub hd)
    have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hr)).1
    have hq1 : 1 ≤ d * r := Nat.mul_pos (by omega) (by omega)
    have h1 := div_totient_le_divisor_card hq1
    have hτdr : ((d * r).divisors.card : ℝ) ≤ D_q ^ 2 := by
      have hle : ((d * r).divisors.card : ℝ) ≤ (d.divisors.card : ℝ) * (r.divisors.card : ℝ) := by
        exact_mod_cast card_divisors_mul_le d r
      calc _ ≤ D_q * D_q := hle.trans (mul_le_mul (hτD d hd) (hτR d hd r hr) (Nat.cast_nonneg _) (by positivity))
        _ = D_q ^ 2 := by ring
    have hphi_pos : (0 : ℝ) < (Nat.totient (d * r) : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
    have hq_lo : (D : ℝ) * (R : ℝ) ≤ ((d * r : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact mul_le_mul (by exact_mod_cast hdI.1) (by exact_mod_cast hrI.1) (by positivity) (by positivity)
    rw [div_le_div_iff₀ hphi_pos (by positivity)]
    have h2 := (div_le_iff₀ hphi_pos).mp (h1.trans hτdr)
    linarith only [h2, hq_lo]

  have hgoal : ‖type2S1Sum2 D_set N_set R_set β a c M M_cap - type2S1Main0 D_set N_set R_set β c M‖ ≤
      32 * C_s2 * (R : ℝ) * N ^ 2 * D_q ^ 3 := by
    dsimp only [type2S1Sum2, type2S1Main0]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hper_d : ∀ d ∈ D_set,
        ‖(∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
            let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
            c d r₁ * starRingEnd ℂ (c d r₂) * (((1 / (Nat.totient (d * r₂) : ℝ) : ℝ) : ℂ)) *
              starRingEnd ℂ (N_sum d r₂) *
              ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)), β n₁ *
                ∑ m ∈ Finset.Icc 1 M_cap,
                  if m.Coprime W ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) then
                    ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
          (∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
            let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
            c d r₁ * starRingEnd ℂ (c d r₂) *
              (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
              N_sum d r₁ * starRingEnd ℂ (N_sum d r₂))‖ ≤
        16 * C_s2 * (R : ℝ) * N ^ 2 * D_q ^ 3 / (D : ℝ) := by
      intro d hd
      have hdI := Finset.mem_Icc.mp (hDsub hd)
      have hd1 : 1 ≤ d := by omega
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hper_r1 : ∀ r₁ ∈ R_set d,
          ‖(∑ r₂ ∈ R_set d,
              let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
              c d r₁ * starRingEnd ℂ (c d r₂) * (((1 / (Nat.totient (d * r₂) : ℝ) : ℝ) : ℂ)) *
                starRingEnd ℂ (N_sum d r₂) *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)), β n₁ *
                  ∑ m ∈ Finset.Icc 1 M_cap,
                    if m.Coprime W ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) then
                      ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
            (∑ r₂ ∈ R_set d,
              let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
              c d r₁ * starRingEnd ℂ (c d r₂) *
                (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                N_sum d r₁ * starRingEnd ℂ (N_sum d r₂))‖ ≤
          8 * C_s2 * N ^ 2 * D_q ^ 3 / (D : ℝ) := by
        intro r₁ hr₁
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        have hper_r2 : ∀ r₂ ∈ R_set d,
            ‖(let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
              c d r₁ * starRingEnd ℂ (c d r₂) * (((1 / (Nat.totient (d * r₂) : ℝ) : ℝ) : ℂ)) *
                starRingEnd ℂ (N_sum d r₂) *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)), β n₁ *
                  ∑ m ∈ Finset.Icc 1 M_cap,
                    if m.Coprime W ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) then
                      ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
             (let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
              c d r₁ * starRingEnd ℂ (c d r₂) *
                (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                N_sum d r₁ * starRingEnd ℂ (N_sum d r₂))‖ ≤
            4 * C_s2 * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (R : ℝ)) := by
          intro r₂ hr₂
          obtain ⟨hr1I, hsq1, hdr1⟩ := Finset.mem_filter.mp (hRsub d hd hr₁)
          obtain ⟨hr2I, hsq2, hdr2⟩ := Finset.mem_filter.mp (hRsub d hd hr₂)
          have hr1_pos : 1 ≤ r₁ := by have := (Finset.mem_Icc.mp hr1I).1; omega
          have hr2_pos : 1 ≤ r₂ := by have := (Finset.mem_Icc.mp hr2I).1; omega
          have hdec := coprime_sqf_decomp hd1 hr1_pos hr2_pos hsq1 hsq2 hdr1 hdr2
          set g := Nat.gcd r₁ r₂; set s₁ := r₁ / g; set s₂ := r₂ / g; set W := d * g * s₁ * s₂
          have hW_eq : W = (d * r₁) * s₂ := by
            calc W = d * (g * s₁) * s₂ := by dsimp only [W]; ring
              _ = (d * r₁) * s₂ := by rw [hdec.2.2.2.1]
          have hcop_q1_s2 : (d * r₁).Coprime s₂ := by
            rw [← hdec.2.2.2.1, ← mul_assoc]; exact hdec.2.2.2.2.2.2.1.mul_left hdec.2.2.2.2.2.2.2.1
          have htot_rat : (1 / (Nat.totient (d * r₂) : ℝ)) * (M * (Nat.totient s₂ : ℝ) / (W : ℝ)) =
              M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) := by
            have h3 : (Nat.totient (d * r₂) : ℝ) = (Nat.totient (d * g) : ℝ) * (Nat.totient s₂ : ℝ) := by
              exact_mod_cast hdec.2.2.2.2.2.2.2.2.2.2
            have hp0 : (0 : ℝ) < (Nat.totient (d * g) : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos hd1 hdec.1))
            have hp2 : (0 : ℝ) < (Nat.totient s₂ : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hdec.2.2.1)
            have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd1 hdec.1) hdec.2.1) hdec.2.2.1)
            rw [h3]; field_simp [hp0.ne', hp2.ne', hWpos.ne']
          have hfac : c d r₁ * starRingEnd ℂ (c d r₂) * (((1 / (Nat.totient (d * r₂) : ℝ) : ℝ) : ℂ)) *
                starRingEnd ℂ (N_sum d r₂) *
                (∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)), β n₁ *
                  ∑ m ∈ Finset.Icc 1 M_cap,
                    if m.Coprime W ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) then
                      ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
              c d r₁ * starRingEnd ℂ (c d r₂) *
                (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                N_sum d r₁ * starRingEnd ℂ (N_sum d r₂) =
              (c d r₁ * starRingEnd ℂ (c d r₂) * (((1 / (Nat.totient (d * r₂) : ℝ) : ℝ) : ℂ)) *
                starRingEnd ℂ (N_sum d r₂)) *
              ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)), β n₁ *
                ((∑ m ∈ Finset.Icc 1 M_cap,
                    if m.Coprime ((d * r₁) * s₂) ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) then
                      ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
                  (((M * (Nat.totient s₂ : ℝ) / (((d * r₁) * s₂ : ℕ) : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0) := by
            have htotC : (((1 / (Nat.totient (d * r₂) : ℝ) : ℝ) : ℂ)) *
                (((M * (Nat.totient s₂ : ℝ) / (W : ℝ)) : ℝ) : ℂ) =
                (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) := by
              rw [← Complex.ofReal_mul, htot_rat]
            rw [← hW_eq]; simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_sub]
            refine congrArg (fun z => (c d r₁ * starRingEnd ℂ (c d r₂) * (((1 / (Nat.totient (d * r₂) : ℝ) : ℝ) : ℂ)) *
              starRingEnd ℂ (N_sum d r₂) *
              ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)), β n₁ *
                ∑ m ∈ Finset.Icc 1 M_cap,
                  if m.Coprime W ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) then
                    ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) - z) ?_
            dsimp only [N_sum, type2S1Nsum]
            calc _ = c d r₁ * starRingEnd ℂ (c d r₂) *
                  starRingEnd ℂ (∑ n ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₂)), β n) *
                  (∑ n ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)), β n) *
                  ((((1 / (Nat.totient (d * r₂) : ℝ) : ℝ) : ℂ)) *
                    (((M * (Nat.totient s₂ : ℝ) / (W : ℝ)) : ℝ) : ℂ)) * 𝓕 (dispPhiS : ℝ → ℂ) 0 := by
                  rw [htotC]; ring
              _ = _ := by ring
          dsimp only; rw [hfac, norm_mul]
          have hτs2 : (s₂.divisors.card : ℝ) ≤ D_q :=
            (by exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hr2_pos) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right r₁ r₂))) :
              (s₂.divisors.card : ℝ) ≤ (r₂.divisors.card : ℝ)).trans (hτR d hd r₂ hr₂)
          have hsum_n1 : ‖∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)), β n₁ *
                ((∑ m ∈ Finset.Icc 1 M_cap,
                    if m.Coprime ((d * r₁) * s₂) ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) then
                      ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
                  (((M * (Nat.totient s₂ : ℝ) / (((d * r₁) * s₂ : ℕ) : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0)‖ ≤
              (2 * N) * (C_s2 * D_q) := by
            refine (norm_sum_le _ _).trans ?_
            calc ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)), ‖β n₁ *
                  ((∑ m ∈ Finset.Icc 1 M_cap,
                      if m.Coprime ((d * r₁) * s₂) ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) then
                        ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
                    (((M * (Nat.totient s₂ : ℝ) / (((d * r₁) * s₂ : ℕ) : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0)‖
                ≤ ∑ _n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)), (C_s2 * D_q) := by
                  refine Finset.sum_le_sum fun n₁ hn₁ => ?_
                  obtain ⟨hn1N, hn1c⟩ := Finset.mem_filter.mp hn₁
                  rw [norm_mul]
                  have hps := hs2_pois (Nat.mul_pos hd1 hr1_pos) hdec.2.2.1 hcop_q1_s2 hMpos le_rfl hn1c (hac d hd r₁ hr₁).1
                  exact (mul_le_mul (hNset n₁ hn1N).2.2 (hps.trans (mul_le_mul_of_nonneg_left hτs2 hC_s2.le))
                    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
              _ = ((N_set.filter (fun n : ℕ => n.Coprime (d * r₁))).card : ℝ) * (C_s2 * D_q) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (2 * N) * (C_s2 * D_q) := mul_le_mul_of_nonneg_right
                  ((by exact_mod_cast Finset.card_filter_le _ _ : _ ≤ (N_set.card : ℝ)).trans hNcard) (by positivity)
          have hcoef : ‖c d r₁ * starRingEnd ℂ (c d r₂) * (((1 / (Nat.totient (d * r₂) : ℝ) : ℝ) : ℂ)) *
                starRingEnd ℂ (N_sum d r₂)‖ ≤ 2 * N * D_q ^ 2 / ((D : ℝ) * (R : ℝ)) := by
            simp only [norm_mul, starRingEnd_apply, norm_star, Complex.norm_real,
              Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (Nat.totient (d * r₂) : ℝ))]
            have hc12 : ‖c d r₁‖ * ‖c d r₂‖ ≤ 1 :=
              (mul_le_mul (hac d hd r₁ hr₁).2 (hac d hd r₂ hr₂).2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
            calc ‖c d r₁‖ * ‖c d r₂‖ * (1 / (Nat.totient (d * r₂) : ℝ)) * ‖N_sum d r₂‖
                ≤ 1 * (D_q ^ 2 / ((D : ℝ) * (R : ℝ))) * (2 * N) :=
                  mul_le_mul (mul_le_mul hc12 (hinv_tot_dr d hd r₂ hr₂) (by positivity) zero_le_one)
                    (hN_sum_bd d r₂) (norm_nonneg _) (by positivity)
              _ = 2 * N * D_q ^ 2 / ((D : ℝ) * (R : ℝ)) := by ring
          calc _ ≤ (2 * N * D_q ^ 2 / ((D : ℝ) * (R : ℝ))) * ((2 * N) * (C_s2 * D_q)) :=
                mul_le_mul hcoef hsum_n1 (norm_nonneg _) (by positivity)
            _ = 4 * C_s2 * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (R : ℝ)) := by ring
        calc _ ≤ ∑ _r₂ ∈ R_set d, (4 * C_s2 * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (R : ℝ))) := Finset.sum_le_sum hper_r2
          _ = ((R_set d).card : ℝ) * (4 * C_s2 * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (R : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (R : ℝ)) * (4 * C_s2 * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (R : ℝ))) := mul_le_mul_of_nonneg_right (hRcard d hd) (by positivity)
          _ = 8 * C_s2 * N ^ 2 * D_q ^ 3 / (D : ℝ) := by field_simp [hDpos.ne', hRpos.ne']; ring
      calc _ ≤ ∑ _r₁ ∈ R_set d, (8 * C_s2 * N ^ 2 * D_q ^ 3 / (D : ℝ)) := Finset.sum_le_sum hper_r1
        _ = ((R_set d).card : ℝ) * (8 * C_s2 * N ^ 2 * D_q ^ 3 / (D : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (R : ℝ)) * (8 * C_s2 * N ^ 2 * D_q ^ 3 / (D : ℝ)) := mul_le_mul_of_nonneg_right (hRcard d hd) (by positivity)
        _ = 16 * C_s2 * (R : ℝ) * N ^ 2 * D_q ^ 3 / (D : ℝ) := by ring
    calc _ ≤ ∑ _d ∈ D_set, (16 * C_s2 * (R : ℝ) * N ^ 2 * D_q ^ 3 / (D : ℝ)) := Finset.sum_le_sum hper_d
      _ = (D_set.card : ℝ) * (16 * C_s2 * (R : ℝ) * N ^ 2 * D_q ^ 3 / (D : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (D : ℝ)) * (16 * C_s2 * (R : ℝ) * N ^ 2 * D_q ^ 3 / (D : ℝ)) := mul_le_mul_of_nonneg_right hDcard (by positivity)
      _ = 32 * C_s2 * (R : ℝ) * N ^ 2 * D_q ^ 3 := by field_simp [hDpos.ne']; ring
  exact hgoal

end
end MaynardPascadi.Part1Type2S1
