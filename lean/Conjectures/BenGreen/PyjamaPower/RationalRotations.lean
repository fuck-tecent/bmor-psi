import Mathlib
import Conjectures.BenGreen.PyjamaPower.Defs
import Conjectures.BenGreen.PyjamaPower.RationalRotationsCore

/-!
# Section 3: Rational Rotations (`lem_pair`, `lem_spacing`, `lem_approx`)

Completes Section 3 of Korsky (2026) on top of `RationalRotationsCore`:
- `heavy_prefix_card_le`, `diff_residue_card_le`, `lem_pair_fiber`, `lem_pair`.
- Pairing argument, periodicity, hitting-set net (`lem_spacing`), and `lem_approx`.
-/

noncomputable section

namespace PyjamaUpper

open Finset Real PyjamaUpper.Sec3
open scoped BigOperators Classical

namespace Sec3Helpers

/-! ## Part 4b: Heavy-Digit Bound and `lem_pair` -/

/-- Conditioning step of `lem_pair`: on a single fiber `(record, initial digits)` of length `s`,
averaging over `ν ∈ (ZMod (P^1))ˣ` hits at least `(P-1) * ((ε/32) * |L| - √2 * P^(-1/8) * |E|)`. -/
private lemma lem_pair_fiber (sp : SplitPrime) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hP_large : 1 / (sp.P : ℝ) ≤ ε / 64)
    (R1 : sp.UnitReps 1 le_rfl) {n : ℕ} (hn : 1 ≤ n) (Rn : sp.UnitReps n hn)
    (M_g : ℕ) (hMg_pos : 0 < M_g) (hMg_ge : 32 / ε ≤ (M_g : ℝ))
    (t : ℕ) (Xpt : ℂ) (s : Fin n)
    (r : ZMod R1.Den × ZMod R1.Den × Fin M_g × Fin M_g)
    (pref : ZMod (sp.P ^ s.val)) :
    letI : NeZero (sp.P ^ n) := sp.neZero_P_pow n
    letI : NeZero (sp.P ^ 1) := sp.neZero_P_pow 1
    letI : NeZero (sp.P ^ s.val) := sp.neZero_P_pow s.val
    letI : NeZero (sp.P ^ (s.val + 1)) := sp.neZero_P_pow (s.val + 1)
    let Ufn : (ZMod (sp.P ^ n))ˣ → GaussianInt := fun μ => roundG (Rn.rot μ * sp.theta ^ t * Xpt)
    let recFn : (ZMod (sp.P ^ n))ˣ → ZMod R1.Den × ZMod R1.Den × Fin M_g × Fin M_g := fun μ =>
      let w := Rn.rot μ * sp.theta ^ t * Xpt
      let u := roundG w
      let e := w - gaussToC u
      ((u.re : ZMod R1.Den), (u.im : ZMod R1.Den), cell1D M_g hMg_pos e.re, cell1D M_g hMg_pos e.im)
    let E := Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ =>
      recFn μ = r ∧ sp.modPi0 s.val (Ufn μ) = pref
    let L := E.filter fun μ =>
      ((Finset.univ.filter fun μ' : (ZMod (sp.P ^ n))ˣ =>
          recFn μ' = r ∧ sp.modPi0 (s.val + 1) (Ufn μ') = sp.modPi0 (s.val + 1) (Ufn μ)).card : ℝ) ≤
        (E.card : ℝ) * (sp.P : ℝ) ^ (-(1 : ℝ) / 4)
    ((sp.P - 1 : ℕ) : ℝ) * ((ε / 32) * (L.card : ℝ) -
        Real.sqrt 2 * (sp.P : ℝ) ^ (-(1 : ℝ) / 8) * (E.card : ℝ)) ≤
      ∑ ν : (ZMod (sp.P ^ 1))ˣ,
        ((E.filter fun μ =>
          Hits (ε / 4) (R1.rot ν * sp.theta ^ (s.val + 1 + t) * Rn.rot μ) Xpt).card : ℝ) := by
  have : NeZero sp.P := ⟨sp.hP.ne_zero⟩
  have : NeZero (sp.P ^ n) := sp.neZero_P_pow n
  have : NeZero (sp.P ^ 1) := sp.neZero_P_pow 1
  have : NeZero (sp.P ^ s.val) := sp.neZero_P_pow s.val
  have : NeZero (sp.P ^ (s.val + 1)) := sp.neZero_P_pow (s.val + 1)
  have : NeZero R1.Den := ⟨by have := R1.hDen_pos; omega⟩
  have hPpos : (0 : ℝ) < (sp.P : ℝ) := by exact_mod_cast sp.hP.pos
  dsimp only
  let Ufn : (ZMod (sp.P ^ n))ˣ → GaussianInt := fun μ => roundG (Rn.rot μ * sp.theta ^ t * Xpt)
  let recFn : (ZMod (sp.P ^ n))ˣ → ZMod R1.Den × ZMod R1.Den × Fin M_g × Fin M_g := fun μ =>
    let w := Rn.rot μ * sp.theta ^ t * Xpt
    let u := roundG w
    let e := w - gaussToC u
    ((u.re : ZMod R1.Den), (u.im : ZMod R1.Den), cell1D M_g hMg_pos e.re, cell1D M_g hMg_pos e.im)
  let E := Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ =>
    recFn μ = r ∧ sp.modPi0 s.val (Ufn μ) = pref
  let L := E.filter fun μ =>
    ((Finset.univ.filter fun μ' : (ZMod (sp.P ^ n))ˣ =>
        recFn μ' = r ∧ sp.modPi0 (s.val + 1) (Ufn μ') = sp.modPi0 (s.val + 1) (Ufn μ)).card : ℝ) ≤
      (E.card : ℝ) * (sp.P : ℝ) ^ (-(1 : ℝ) / 4)
  show ((sp.P - 1 : ℕ) : ℝ) * ((ε / 32) * (L.card : ℝ) -
      Real.sqrt 2 * (sp.P : ℝ) ^ (-(1 : ℝ) / 8) * (E.card : ℝ)) ≤
    ∑ ν : (ZMod (sp.P ^ 1))ˣ,
      ((E.filter fun μ =>
        Hits (ε / 4) (R1.rot ν * sp.theta ^ (s.val + 1 + t) * Rn.rot μ) Xpt).card : ℝ)
  by_cases hE_empty : E = ∅
  · have hL_empty : L = ∅ := by simp [L, hE_empty]
    rw [hE_empty, hL_empty]
    simp
  obtain ⟨μ₀, hμ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hE_empty
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨μ₀, hμ₀⟩)
  set U₀ : GaussianInt := Ufn μ₀
  set e_c : ℂ := cellCenter2D M_g (r.2.2.1, r.2.2.2)
  have hex_j : ∀ μ ∈ E, ∃ j : GaussianInt,
      Ufn μ = U₀ + (R1.Den : GaussianInt) * sp.pi ^ s.val * j := by
    intro μ hμ
    have hr₁ : recFn μ = r := (Finset.mem_filter.mp hμ).2.1
    have hr₀ : recFn μ₀ = r := (Finset.mem_filter.mp hμ₀).2.1
    have hB_dvd : (R1.Den : GaussianInt) ∣ (Ufn μ - U₀) := by
      have hre_mod : (((Ufn μ).re : ℤ) : ZMod R1.Den) = ((U₀.re : ℤ) : ZMod R1.Den) :=
        congr_arg Prod.fst (hr₁.trans hr₀.symm)
      have him_mod : (((Ufn μ).im : ℤ) : ZMod R1.Den) = ((U₀.im : ℤ) : ZMod R1.Den) :=
        congr_arg (fun z => z.2.1) (hr₁.trans hr₀.symm)
      have hdre : (R1.Den : ℤ) ∣ ((Ufn μ).re - U₀.re) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr hre_mod
      have hdim : (R1.Den : ℤ) ∣ ((Ufn μ).im - U₀.im) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr him_mod
      obtain ⟨qr, hqr⟩ := hdre
      obtain ⟨qi, hqi⟩ := hdim
      refine ⟨⟨qr, qi⟩, ?_⟩
      ext
      · change (Ufn μ).re - U₀.re = (R1.Den : ℤ) * qr + (-1) * 0 * qi; linarith
      · change (Ufn μ).im - U₀.im = (R1.Den : ℤ) * qi + 0 * qr; linarith
    obtain ⟨q, hq⟩ := hB_dvd
    have hpi_dvd : sp.pi ^ s.val ∣ q := by
      rw [← sp.modPi0_eq_zero_iff_dvd]
      by_cases hs0 : s.val = 0
      · rw [hs0]
        have : Subsingleton (ZMod (sp.P ^ 0)) := by rw [pow_zero]; infer_instance
        exact Subsingleton.elim _ _
      · have hdiff0 : sp.modPi0 s.val (Ufn μ - U₀) = 0 := by
          rw [map_sub, (Finset.mem_filter.mp hμ).2.2, (Finset.mem_filter.mp hμ₀).2.2, sub_self]
        rw [hq, map_mul, map_natCast] at hdiff0
        have hBu : IsUnit (R1.Den : ZMod (sp.P ^ s.val)) :=
          (ZMod.isUnit_iff_coprime _ _).mpr (R1.hDen_cop.pow_right s.val)
        exact hBu.mul_right_eq_zero.mp hdiff0
    obtain ⟨j, hj⟩ := hpi_dvd
    refine ⟨j, eq_add_of_sub_eq' (by rw [hq, hj]; ring)⟩
  let jOf : (ZMod (sp.P ^ n))ˣ → GaussianInt := fun μ =>
    if h : μ ∈ E then (hex_j μ h).choose else 0
  have hjOf : ∀ μ ∈ E, Ufn μ = U₀ + (R1.Den : GaussianInt) * sp.pi ^ s.val * jOf μ :=
    fun μ hμ => by simp only [jOf, hμ, ↓reduceDIte]; exact (hex_j μ hμ).choose_spec
  let castP : ZMod (sp.P ^ 1) →+* ZMod sp.P := ZMod.castHom (by simp) (ZMod sp.P)
  let digOf : (ZMod (sp.P ^ n))ˣ → ZMod sp.P := fun μ => castP (sp.modPi 1 le_rfl (jOf μ))
  have hdig_iff : ∀ μ₁ ∈ E, ∀ μ₂ ∈ E,
      digOf μ₁ = digOf μ₂ ↔ sp.modPi0 (s.val + 1) (Ufn μ₁) = sp.modPi0 (s.val + 1) (Ufn μ₂) := by
    intro μ₁ h₁ μ₂ h₂
    have hcast_inj : Function.Injective castP := by
      intro u v huv
      have h1 : (u.val : ZMod sp.P) = (v.val : ZMod sp.P) := by
        have := huv
        rw [← ZMod.natCast_zmod_val u, ← ZMod.natCast_zmod_val v, map_natCast, map_natCast] at this
        exact this
      have hval := congr_arg ZMod.val h1
      rw [ZMod.val_natCast_of_lt (by simpa [pow_one] using u.val_lt),
          ZMod.val_natCast_of_lt (by simpa [pow_one] using v.val_lt)] at hval
      exact ZMod.val_injective (sp.P ^ 1) hval
    constructor
    · intro hd
      have h1 : sp.modPi 1 le_rfl (jOf μ₁ - jOf μ₂) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr (hcast_inj hd)
      have hdvd1 : sp.pi ∣ (jOf μ₁ - jOf μ₂) := by
        simpa [pow_one] using (sp.modPi_eq_zero_iff_dvd 1 le_rfl _).mp h1
      have hdvd_s : sp.pi ^ (s.val + 1) ∣ (Ufn μ₁ - Ufn μ₂) := by
        have heq : Ufn μ₁ - Ufn μ₂ = (R1.Den : GaussianInt) * (sp.pi ^ s.val * (jOf μ₁ - jOf μ₂)) := by
          rw [hjOf μ₁ h₁, hjOf μ₂ h₂]; ring
        rw [heq, pow_succ]
        exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ hdvd1) _
      exact sub_eq_zero.mp (by rw [← map_sub]; exact (sp.modPi0_eq_zero_iff_dvd _ _).mpr hdvd_s)
    · intro hm
      have hdvd_s : sp.pi ^ (s.val + 1) ∣ (Ufn μ₁ - Ufn μ₂) :=
        (sp.modPi0_eq_zero_iff_dvd _ _).mp (by rw [map_sub]; exact sub_eq_zero.mpr hm)
      have heq : Ufn μ₁ - Ufn μ₂ = (R1.Den : GaussianInt) * (sp.pi ^ s.val * (jOf μ₁ - jOf μ₂)) := by
        rw [hjOf μ₁ h₁, hjOf μ₂ h₂]; ring
      rw [heq] at hdvd_s
      have hdvd_B : sp.pi ^ (s.val + 1) ∣ sp.pi ^ s.val * (jOf μ₁ - jOf μ₂) := by
        rw [← sp.modPi0_eq_zero_iff_dvd]
        have h0 : sp.modPi0 (s.val + 1) ((R1.Den : GaussianInt) * (sp.pi ^ s.val * (jOf μ₁ - jOf μ₂))) = 0 :=
          (sp.modPi0_eq_zero_iff_dvd _ _).mpr hdvd_s
        rw [map_mul, map_natCast] at h0
        have hBu : IsUnit (R1.Den : ZMod (sp.P ^ (s.val + 1))) :=
          (ZMod.isUnit_iff_coprime _ _).mpr (R1.hDen_cop.pow_right (s.val + 1))
        exact hBu.mul_right_eq_zero.mp h0
      obtain ⟨q, hq⟩ := hdvd_B
      have hpi_ne : sp.pi ^ s.val ≠ 0 := fun h0 => by
        have hC := congr_arg gaussToC h0; rw [map_pow, map_zero] at hC
        exact pow_ne_zero _ sp.gaussToC_pi_ne_zero hC
      have hdvd1 : sp.pi ∣ (jOf μ₁ - jOf μ₂) := ⟨q, mul_left_cancel₀ hpi_ne (by rw [hq, pow_succ]; ring)⟩
      have h0 : sp.modPi 1 le_rfl (jOf μ₁ - jOf μ₂) = 0 :=
        (sp.modPi_eq_zero_iff_dvd 1 le_rfl _).mpr (by simpa [pow_one] using hdvd1)
      rw [map_sub] at h0
      exact congr_arg castP (sub_eq_zero.mp h0)
  let ρ : ZMod sp.P → ℝ := fun d => ((L.filter fun μ => digOf μ = d).card : ℝ) / (E.card : ℝ)
  have hρ_nn : ∀ d, 0 ≤ ρ d := fun d => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hρ_sum_eq : ∑ d : ZMod sp.P, ρ d = (L.card : ℝ) / (E.card : ℝ) := by
    simp only [ρ, ← Finset.sum_div]
    congr 1
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := digOf) (s := L)
      (t := (Finset.univ : Finset (ZMod sp.P))) (fun _ _ => Finset.mem_univ _)).symm
  have hρ_sum : ∑ d : ZMod sp.P, ρ d ≤ 1 := by
    rw [hρ_sum_eq, div_le_one hE_pos]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ E)
  have hρ_max : ∀ d, ρ d ≤ (sp.P : ℝ) ^ (-(1 : ℝ) / 4) := by
    intro d
    simp only [ρ]
    rw [div_le_iff₀ hE_pos]
    by_cases hLd : L.filter (fun μ => digOf μ = d) = ∅
    · rw [hLd, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (Real.rpow_nonneg hPpos.le _) (Nat.cast_nonneg _)
    obtain ⟨μ₁, hμ₁⟩ := Finset.nonempty_iff_ne_empty.mpr hLd
    have hμ₁L : μ₁ ∈ L := (Finset.mem_filter.mp hμ₁).1
    have hμ₁E : μ₁ ∈ E := (Finset.mem_filter.mp hμ₁L).1
    have hμ₁d : digOf μ₁ = d := (Finset.mem_filter.mp hμ₁).2
    have hlight := (Finset.mem_filter.mp hμ₁L).2
    have hsub : L.filter (fun μ => digOf μ = d) ⊆
        Finset.univ.filter (fun μ' : (ZMod (sp.P ^ n))ˣ =>
          recFn μ' = r ∧ sp.modPi0 (s.val + 1) (Ufn μ') = sp.modPi0 (s.val + 1) (Ufn μ₁)) := by
      intro μ hμ
      have hμE : μ ∈ E := (Finset.mem_filter.mp (Finset.mem_filter.mp hμ).1).1
      have hμd : digOf μ = d := (Finset.mem_filter.mp hμ).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(Finset.mem_filter.mp hμE).2.1, (hdig_iff μ hμE μ₁ hμ₁E).mp (hμd.trans hμ₁d.symm)⟩
    have hcard_le : ((L.filter fun μ => digOf μ = d).card : ℝ) ≤
        ((Finset.univ.filter fun μ' : (ZMod (sp.P ^ n))ˣ =>
          recFn μ' = r ∧ sp.modPi0 (s.val + 1) (Ufn μ') = sp.modPi0 (s.val + 1) (Ufn μ₁)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith
  have hc_unit : IsUnit ((sp.a₀ : ZMod sp.P) * (R1.Den : ZMod sp.P) *
      (castP (sp.modPi 1 le_rfl (star sp.pi))) ^ (s.val + 1)) := by
    have ha₀u : IsUnit (sp.a₀ : ZMod sp.P) := by
      refine (ZMod.isUnit_iff_coprime _ _).mpr ?_
      rw [Nat.coprime_comm]; exact sp.hP.coprime_iff_not_dvd.mpr sp.not_dvd_a₀
    have hBu : IsUnit (R1.Den : ZMod sp.P) := (ZMod.isUnit_iff_coprime _ _).mpr R1.hDen_cop
    have hst : IsUnit (castP (sp.modPi 1 le_rfl (star sp.pi))) :=
      (sp.isUnit_modPi_star_pi 1 le_rfl).map castP
    exact (ha₀u.mul hBu).mul (hst.pow _)
  let cUnit : (ZMod sp.P)ˣ := hc_unit.unit
  let castPUnits : (ZMod (sp.P ^ 1))ˣ ≃ (ZMod sp.P)ˣ :=
    Units.mapEquiv (ZMod.ringEquivCongr (pow_one sp.P)).toMulEquiv
  let aEquiv : (ZMod (sp.P ^ 1))ˣ ≃ (ZMod sp.P)ˣ := castPUnits.trans (Equiv.mulLeft cUnit)
  let β : (ZMod sp.P)ˣ → ℝ := fun a =>
    (R1.rot (aEquiv.symm a) * sp.theta ^ (s.val + 1) * (gaussToC U₀ + e_c)).re
  have hdisc := zmod_discrepancy_hit sp.hP sp.P_ge_five hε0 hε1 hP_large ρ hρ_nn hρ_max hρ_sum β
  have hhit_imp : ∀ (ν : (ZMod (sp.P ^ 1))ˣ) (μ : (ZMod (sp.P ^ n))ˣ) (_hμ : μ ∈ E),
      distInt ((((aEquiv ν : ZMod sp.P) * digOf μ).val : ℝ) / (sp.P : ℝ) + β (aEquiv ν)) ≤ ε / 8 →
      Hits (ε / 4) (R1.rot ν * sp.theta ^ (s.val + 1 + t) * Rn.rot μ) Xpt := by
    intro ν μ hμ hdist
    have hnorm_rot : ‖R1.rot ν * sp.theta ^ (s.val + 1 + t) * Rn.rot μ‖ = 1 := by
      rw [norm_mul, norm_mul, R1.norm_rot ν, norm_pow, sp.norm_theta, one_pow, Rn.norm_rot μ]; ring
    refine ⟨hnorm_rot, ?_⟩
    set w : ℂ := Rn.rot μ * sp.theta ^ t * Xpt
    set e : ℂ := w - gaussToC (Ufn μ)
    have hprod_eq : (R1.rot ν * sp.theta ^ (s.val + 1 + t) * Rn.rot μ) * Xpt =
        R1.rot ν * sp.theta ^ (s.val + 1) * (gaussToC U₀ + e_c) +
        R1.rot ν * sp.theta ^ (s.val + 1) * (e - e_c) +
        gaussToC (R1.num ν * (star sp.pi) ^ (s.val + 1) * jOf μ) / gaussToC sp.pi := by
      have hB0 : ((R1.Den : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := R1.hDen_pos; omega)
      have hpi0 : gaussToC sp.pi ≠ 0 := sp.gaussToC_pi_ne_zero
      have hterm3 : R1.rot ν * sp.theta ^ (s.val + 1) *
          gaussToC ((R1.Den : GaussianInt) * sp.pi ^ s.val * jOf μ) =
          gaussToC (R1.num ν * (star sp.pi) ^ (s.val + 1) * jOf μ) / gaussToC sp.pi := by
        unfold SplitPrime.UnitReps.rot SplitPrime.theta
        simp only [map_mul, map_pow, map_natCast]
        rw [div_pow, pow_succ (gaussToC sp.pi) s.val]
        field_simp [hB0, hpi0]
      have hw_eq : w = gaussToC U₀ + e_c + (e - e_c) +
          gaussToC ((R1.Den : GaussianInt) * sp.pi ^ s.val * jOf μ) := by
        have : w = gaussToC (Ufn μ) + e := by simp [e]
        rw [this, hjOf μ hμ, map_add]; ring
      calc (R1.rot ν * sp.theta ^ (s.val + 1 + t) * Rn.rot μ) * Xpt
          = R1.rot ν * sp.theta ^ (s.val + 1) * w := by simp only [w, pow_add]; ring
        _ = R1.rot ν * sp.theta ^ (s.val + 1) * (gaussToC U₀ + e_c) +
            R1.rot ν * sp.theta ^ (s.val + 1) * (e - e_c) +
            R1.rot ν * sp.theta ^ (s.val + 1) *
              gaussToC ((R1.Den : GaussianInt) * sp.pi ^ s.val * jOf μ) := by rw [hw_eq]; ring
        _ = _ := by rw [hterm3]
    have herr_re : |(R1.rot ν * sp.theta ^ (s.val + 1) * (e - e_c)).re| ≤ ε / 32 := by
      have hr_eq : recFn μ = r := (Finset.mem_filter.mp hμ).2.1
      have hc1 : cell1D M_g hMg_pos e.re = r.2.2.1 := congr_arg (fun z => z.2.2.1) hr_eq
      have hc2 : cell1D M_g hMg_pos e.im = r.2.2.2 := congr_arg (fun z => z.2.2.2) hr_eq
      have he_close : ‖e - e_c‖ ≤ 1 / (M_g : ℝ) := by
        have hre_e : |e.re| ≤ 1 / 2 := by simpa [e, Ufn, gaussToC_re] using abs_re_sub_roundG w
        have him_e : |e.im| ≤ 1 / 2 := by simpa [e, Ufn, gaussToC_im] using abs_im_sub_roundG w
        simpa [e_c, hc1, hc2] using norm_sub_cellCenter2D_le hMg_pos hre_e him_e
      have h1Mg : 1 / (M_g : ℝ) ≤ ε / 32 := by
        have hMg_posR : (0 : ℝ) < (M_g : ℝ) := by exact_mod_cast hMg_pos
        rw [div_le_div_iff₀ hMg_posR (by norm_num : (0 : ℝ) < 32)]
        linarith [(div_le_iff₀ hε0).mp hMg_ge]
      calc |(R1.rot ν * sp.theta ^ (s.val + 1) * (e - e_c)).re|
          ≤ ‖R1.rot ν * sp.theta ^ (s.val + 1) * (e - e_c)‖ := Complex.abs_re_le_norm _
        _ = ‖e - e_c‖ := by
            rw [norm_mul, norm_mul, R1.norm_rot ν, norm_pow, sp.norm_theta, one_pow, one_mul, one_mul]
        _ ≤ 1 / (M_g : ℝ) := he_close
        _ ≤ ε / 32 := h1Mg
    set v : GaussianInt := R1.num ν * (star sp.pi) ^ (s.val + 1) * jOf μ
    have hv_re : (gaussToC v / gaussToC sp.pi).re = (((v * star sp.pi).re : ℤ) : ℝ) / (sp.P : ℝ) := by
      have hP0C : ((sp.P : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr sp.hP.ne_zero
      have hmul : gaussToC v / gaussToC sp.pi = gaussToC (v * star sp.pi) / ((sp.P : ℕ) : ℂ) := by
        rw [div_eq_div_iff sp.gaussToC_pi_ne_zero hP0C]
        have hm : gaussToC sp.pi * gaussToC (star sp.pi) = ((sp.P : ℕ) : ℂ) := by
          rw [← map_mul, sp.pi_mul_star, map_natCast]
        rw [← hm, map_mul gaussToC v (star sp.pi)]; ring
      rw [hmul, show ((sp.P : ℕ) : ℂ) = ((sp.P : ℝ) : ℂ) by simp, Complex.div_ofReal_re, gaussToC_re]
    have hv_mod : (((v * star sp.pi).re : ℤ) : ZMod sp.P) = (aEquiv ν : ZMod sp.P) * digOf μ := by
      rw [sp.mul_star_pi_re_mod_P v]
      simp only [v, map_mul, map_pow, R1.hmod ν, map_natCast]
      have hν_eq : castP (ν : ZMod (sp.P ^ 1)) = (castPUnits ν : ZMod sp.P) := by
        change ZMod.castHom (by simp) (ZMod sp.P) (ν : ZMod (sp.P ^ 1)) =
          (ZMod.ringEquivCongr (pow_one sp.P)) (ν : ZMod (sp.P ^ 1))
        have h1 : (ZMod.ringEquivCongr (pow_one sp.P)).toRingHom =
            ZMod.castHom (by simp) (ZMod sp.P) := Subsingleton.elim _ _
        exact (congr_fun (congr_arg DFunLike.coe h1) (ν : ZMod (sp.P ^ 1))).symm
      change (sp.a₀ : ZMod sp.P) * ((R1.Den : ZMod sp.P) * castP (ν : ZMod (sp.P ^ 1)) *
          (castP (sp.modPi 1 le_rfl (star sp.pi))) ^ (s.val + 1) * digOf μ) =
        ((cUnit : ZMod sp.P) * (castPUnits ν : ZMod sp.P)) * digOf μ
      rw [hν_eq]
      change (sp.a₀ : ZMod sp.P) * ((R1.Den : ZMod sp.P) * (castPUnits ν : ZMod sp.P) *
          (castP (sp.modPi 1 le_rfl (star sp.pi))) ^ (s.val + 1) * digOf μ) =
        (((sp.a₀ : ZMod sp.P) * (R1.Den : ZMod sp.P) *
          (castP (sp.modPi 1 le_rfl (star sp.pi))) ^ (s.val + 1)) * (castPUnits ν : ZMod sp.P)) *
          digOf μ
      ring
    have hmod_int : ∃ k : ℤ,
        (((v * star sp.pi).re : ℤ) : ℝ) / (sp.P : ℝ) =
          ((((aEquiv ν : ZMod sp.P) * digOf μ).val : ℝ) / (sp.P : ℝ)) + (k : ℝ) := by
      have hdvd : (sp.P : ℤ) ∣ ((v * star sp.pi).re - (((aEquiv ν : ZMod sp.P) * digOf μ).val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [hv_mod, ZMod.natCast_zmod_val, sub_self]
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨k, ?_⟩
      have hkR : (((v * star sp.pi).re : ℤ) : ℝ) -
          ((((aEquiv ν : ZMod sp.P) * digOf μ).val : ℕ) : ℝ) = (sp.P : ℝ) * (k : ℝ) := by
        exact_mod_cast hk
      have hdiv : (((v * star sp.pi).re : ℤ) : ℝ) / (sp.P : ℝ) -
          ((((aEquiv ν : ZMod sp.P) * digOf μ).val : ℕ) : ℝ) / (sp.P : ℝ) = (k : ℝ) := by
        rw [← sub_div, hkR, mul_div_cancel_left₀ _ hPpos.ne']
      linarith
    obtain ⟨k, hk⟩ := hmod_int
    have hβ_eq : (R1.rot ν * sp.theta ^ (s.val + 1) * (gaussToC U₀ + e_c)).re = β (aEquiv ν) := by
      simp [β]
    rw [hprod_eq, Complex.add_re, Complex.add_re, hβ_eq, hv_re, hk]
    have hrearr : β (aEquiv ν) + (R1.rot ν * sp.theta ^ (s.val + 1) * (e - e_c)).re +
        ((((aEquiv ν : ZMod sp.P) * digOf μ).val : ℝ) / (sp.P : ℝ) + (k : ℝ)) =
        (((((aEquiv ν : ZMod sp.P) * digOf μ).val : ℝ) / (sp.P : ℝ) + β (aEquiv ν)) +
          (R1.rot ν * sp.theta ^ (s.val + 1) * (e - e_c)).re) + (k : ℝ) := by ring
    rw [hrearr, distInt_add_int]
    calc distInt (((((aEquiv ν : ZMod sp.P) * digOf μ).val : ℝ) / (sp.P : ℝ) + β (aEquiv ν)) +
            (R1.rot ν * sp.theta ^ (s.val + 1) * (e - e_c)).re)
        ≤ distInt ((((aEquiv ν : ZMod sp.P) * digOf μ).val : ℝ) / (sp.P : ℝ) + β (aEquiv ν)) +
            |(R1.rot ν * sp.theta ^ (s.val + 1) * (e - e_c)).re| := distInt_add_le_of_abs _ _
      _ ≤ ε / 8 + ε / 32 := add_le_add hdist herr_re
      _ ≤ ε / 4 := by linarith
  have hrew_sum :
      (E.card : ℝ) * ∑ a : (ZMod sp.P)ˣ, ∑ d : ZMod sp.P,
          (if distInt ((((a : ZMod sp.P) * d).val : ℝ) / (sp.P : ℝ) + β a) ≤ ε / 8
            then ρ d else 0) ≤
      ∑ ν : (ZMod (sp.P ^ 1))ˣ,
        ((E.filter fun μ =>
          Hits (ε / 4) (R1.rot ν * sp.theta ^ (s.val + 1 + t) * Rn.rot μ) Xpt).card : ℝ) := by
    have heq1 : ∑ a : (ZMod sp.P)ˣ, ∑ d : ZMod sp.P,
          (if distInt ((((a : ZMod sp.P) * d).val : ℝ) / (sp.P : ℝ) + β a) ≤ ε / 8
            then ρ d else 0) =
        ∑ ν : (ZMod (sp.P ^ 1))ˣ, ∑ d : ZMod sp.P,
          (if distInt ((((aEquiv ν : ZMod sp.P) * d).val : ℝ) / (sp.P : ℝ) + β (aEquiv ν)) ≤ ε / 8
            then ρ d else 0) :=
      (Fintype.sum_equiv aEquiv _ _ fun _ => rfl).symm
    rw [heq1, Finset.mul_sum]
    refine Finset.sum_le_sum fun ν _ => ?_
    rw [Finset.mul_sum]
    have hterm : ∀ d : ZMod sp.P,
        (E.card : ℝ) * (if distInt ((((aEquiv ν : ZMod sp.P) * d).val : ℝ) / (sp.P : ℝ) +
            β (aEquiv ν)) ≤ ε / 8 then ρ d else 0) =
        if distInt ((((aEquiv ν : ZMod sp.P) * d).val : ℝ) / (sp.P : ℝ) + β (aEquiv ν)) ≤ ε / 8
          then ((L.filter fun μ => digOf μ = d).card : ℝ) else 0 := by
      intro d
      split_ifs
      · dsimp only [ρ]; exact mul_div_cancel₀ _ hE_pos.ne'
      · ring
    simp_rw [hterm]
    have hle_nat :
        ∑ d : ZMod sp.P,
          (if distInt ((((aEquiv ν : ZMod sp.P) * d).val : ℝ) / (sp.P : ℝ) + β (aEquiv ν)) ≤ ε / 8
            then (L.filter fun μ => digOf μ = d).card else 0) ≤
        (E.filter fun μ =>
          Hits (ε / 4) (R1.rot ν * sp.theta ^ (s.val + 1 + t) * Rn.rot μ) Xpt).card := by
      set GoodD : Finset (ZMod sp.P) := Finset.univ.filter fun d =>
        distInt ((((aEquiv ν : ZMod sp.P) * d).val : ℝ) / (sp.P : ℝ) + β (aEquiv ν)) ≤ ε / 8
      have h1 : ∑ d : ZMod sp.P,
          (if distInt ((((aEquiv ν : ZMod sp.P) * d).val : ℝ) / (sp.P : ℝ) + β (aEquiv ν)) ≤ ε / 8
            then (L.filter fun μ => digOf μ = d).card else 0) =
          ∑ d ∈ GoodD, (L.filter fun μ => digOf μ = d).card := by
        rw [← Finset.sum_filter]
      rw [h1, ← Finset.card_biUnion (by
        intro d₁ _ d₂ _ hne
        exact Finset.disjoint_left.mpr fun μ h₁ h₂ => by
          simp only [Finset.mem_filter] at h₁ h₂
          exact hne (h₁.2.symm.trans h₂.2))]
      apply Finset.card_le_card
      intro μ hμ
      rcases Finset.mem_biUnion.mp hμ with ⟨d, hd, hμd⟩
      simp only [Finset.mem_filter, GoodD, Finset.mem_univ, true_and] at hd hμd
      have hμE : μ ∈ E := (Finset.mem_filter.mp hμd.1).1
      simp only [Finset.mem_filter]
      exact ⟨hμE, hhit_imp ν μ hμE (by rwa [hμd.2])⟩
    have hcast :
        ∑ d : ZMod sp.P,
          (if distInt ((((aEquiv ν : ZMod sp.P) * d).val : ℝ) / (sp.P : ℝ) + β (aEquiv ν)) ≤ ε / 8
            then ((L.filter fun μ => digOf μ = d).card : ℝ) else 0) =
        ((∑ d : ZMod sp.P,
          if distInt ((((aEquiv ν : ZMod sp.P) * d).val : ℝ) / (sp.P : ℝ) + β (aEquiv ν)) ≤ ε / 8
            then (L.filter fun μ => digOf μ = d).card else 0 : ℕ) : ℝ) := by
      push_cast; refine Finset.sum_congr rfl fun d _ => ?_; split_ifs <;> simp
    rw [hcast]
    exact_mod_cast hle_nat
  have hmul_disc := mul_le_mul_of_nonneg_left hdisc hE_pos.le
  rw [hρ_sum_eq] at hmul_disc
  have hlhs : (E.card : ℝ) * (((sp.P - 1 : ℕ) : ℝ) *
        ((ε / 32) * ((L.card : ℝ) / (E.card : ℝ)) - Real.sqrt 2 * (sp.P : ℝ) ^ (-(1 : ℝ) / 8))) =
      ((sp.P - 1 : ℕ) : ℝ) * ((ε / 32) * (L.card : ℝ) -
        Real.sqrt 2 * (sp.P : ℝ) ^ (-(1 : ℝ) / 8) * (E.card : ℝ)) := by
    have hE0 : (E.card : ℝ) ≠ 0 := hE_pos.ne'
    have hdiv : (E.card : ℝ) * ((L.card : ℝ) / (E.card : ℝ)) = (L.card : ℝ) := mul_div_cancel₀ _ hE0
    calc (E.card : ℝ) * (((sp.P - 1 : ℕ) : ℝ) *
            ((ε / 32) * ((L.card : ℝ) / (E.card : ℝ)) - Real.sqrt 2 * (sp.P : ℝ) ^ (-(1 : ℝ) / 8)))
        = ((sp.P - 1 : ℕ) : ℝ) * ((ε / 32) * ((E.card : ℝ) * ((L.card : ℝ) / (E.card : ℝ))) -
            Real.sqrt 2 * (sp.P : ℝ) ^ (-(1 : ℝ) / 8) * (E.card : ℝ)) := by ring
      _ = _ := by rw [hdiv]
  linarith [hlhs, hmul_disc, hrew_sum]

/-- Core Lemma `lem:pair` (Korsky Section 3, Lemma 3.2). -/
private lemma lem_pair (sp : SplitPrime) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hP_large : 1 / (sp.P : ℝ) ≤ ε / 64)
    (R1 : sp.UnitReps 1 le_rfl) {n : ℕ} (hn : 1 ≤ n) (Rn : sp.UnitReps n hn)
    (h_heavy_small :
      letI : NeZero (sp.P ^ n) := sp.neZero_P_pow n
      25 * ((R1.Den : ℝ) ^ 2 * ((Nat.ceil (32 / ε) : ℕ) : ℝ) ^ 2) ^ 2 *
          ((sp.P : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 * n) ≤
        (1 / 3 : ℝ) * ((Fintype.card (ZMod (sp.P ^ n))ˣ : ℕ) : ℝ))
    (h_err_small : Real.sqrt 2 * (sp.P : ℝ) ^ (-(1 : ℝ) / 8) ≤ ε / (192 * (n : ℝ)))
    {x y : ℂ} {A : GaussianInt}
    (hA_dvd : ((R1.Den * Rn.Den : ℕ) : GaussianInt) ∣ A)
    (hw : ‖x - y - gaussToC A‖ ≤ 1)
    {t : ℕ} (ht_dvd : sp.pi ^ t ∣ A) (ht_max : ¬ (sp.pi ^ (t + 1) ∣ A)) :
    letI : NeZero (sp.P ^ n) := sp.neZero_P_pow n
    letI : NeZero (sp.P ^ 1) := sp.neZero_P_pow 1
    (ε / (192 * (n : ℝ))) *
        (2 * (n : ℝ) * (Fintype.card (ZMod (sp.P ^ n))ˣ : ℝ) *
          (Fintype.card (ZMod (sp.P ^ 1))ˣ : ℝ)) ≤
      ((Finset.univ.filter fun q : Bool × Fin n × (ZMod (sp.P ^ n))ˣ × (ZMod (sp.P ^ 1))ˣ =>
          Hits (ε / 4) (R1.rot q.2.2.2 * sp.theta ^ (q.2.1.val + 1 + t) * Rn.rot q.2.2.1)
            (if q.1 then x else y)).card : ℝ) := by
  have : NeZero sp.P := ⟨sp.hP.ne_zero⟩
  have : NeZero (sp.P ^ n) := sp.neZero_P_pow n
  have : NeZero (sp.P ^ 1) := sp.neZero_P_pow 1
  have : NeZero R1.Den := ⟨by have := R1.hDen_pos; omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set M_g : ℕ := Nat.ceil (32 / ε)
  have hMg_pos : 0 < M_g := Nat.ceil_pos.mpr (by positivity)
  let Rec := ZMod R1.Den × ZMod R1.Den × Fin M_g × Fin M_g
  have hcard_Rec : (Fintype.card Rec : ℝ) = (R1.Den : ℝ) ^ 2 * (M_g : ℝ) ^ 2 := by
    simp only [Rec, Fintype.card_prod, ZMod.card, Fintype.card_fin, Nat.cast_mul]; ring
  let Xpt : Bool → ℂ := fun b => if b then x else y
  let Ufn : Bool → (ZMod (sp.P ^ n))ˣ → GaussianInt := fun b μ =>
    roundG (Rn.rot μ * sp.theta ^ t * Xpt b)
  let recFn : Bool → (ZMod (sp.P ^ n))ˣ → Rec := fun b μ =>
    let w := Rn.rot μ * sp.theta ^ t * Xpt b
    let u := roundG w
    let e := w - gaussToC u
    ((u.re : ZMod R1.Den), (u.im : ZMod R1.Den), cell1D M_g hMg_pos e.re, cell1D M_g hMg_pos e.im)
  let isHeavy : Bool → (s : Fin n) → (ZMod (sp.P ^ n))ˣ → Prop := fun b s μ =>
    ((Finset.univ.filter fun μ' : (ZMod (sp.P ^ n))ˣ =>
        recFn b μ' = recFn b μ ∧ sp.modPi0 s.val (Ufn b μ') = sp.modPi0 s.val (Ufn b μ)).card : ℝ) *
        (sp.P : ℝ) ^ (-(1 : ℝ) / 4) <
      ((Finset.univ.filter fun μ' : (ZMod (sp.P ^ n))ˣ =>
        recFn b μ' = recFn b μ ∧ sp.modPi0 (s.val + 1) (Ufn b μ') = sp.modPi0 (s.val + 1) (Ufn b μ)).card : ℝ)
  set BadMu : Finset (ZMod (sp.P ^ n))ˣ := Finset.univ.filter fun μ =>
    ∀ (b : Bool) (s : Fin n), isHeavy b s μ
  have hBad_card : (BadMu.card : ℝ) ≤ (1 / 3 : ℝ) * (Fintype.card (ZMod (sp.P ^ n))ˣ : ℝ) := by
    let HeavyOf (b : Bool) (r : Rec) : Finset (ZMod (sp.P ^ n)) :=
      let S := Finset.univ.filter fun μ' : (ZMod (sp.P ^ n))ˣ => recFn b μ' = r
      Finset.univ.filter fun z : ZMod (sp.P ^ n) =>
        ∀ j : ℕ, (hj : j < n) →
          ((S.filter fun ω => sp.modPi0 j (Ufn b ω) =
            ZMod.castHom (pow_dvd_pow sp.P (Nat.le_succ j)) (ZMod (sp.P ^ j))
              (ZMod.castHom (pow_dvd_pow sp.P hj) (ZMod (sp.P ^ (j + 1))) z)).card : ℝ) *
              (sp.P : ℝ) ^ (-(1 : ℝ) / 4) <
            ((S.filter fun ω => sp.modPi0 (j + 1) (Ufn b ω) =
              ZMod.castHom (pow_dvd_pow sp.P hj) (ZMod (sp.P ^ (j + 1))) z).card : ℝ)
    have hHeavy_le : ∀ b r, ((HeavyOf b r).card : ℝ) ≤ ((sp.P : ℝ) ^ ((1 : ℝ) / 4)) ^ n :=
      fun b r => heavy_prefix_card_le sp (Ufn b) (Finset.univ.filter fun μ' => recFn b μ' = r) n
    let Pairs : Finset ((Rec × ZMod (sp.P ^ n)) × (Rec × ZMod (sp.P ^ n))) :=
      (Finset.univ.sigma fun r : Rec => HeavyOf true r).map ⟨fun p => (p.1, p.2), fun p₁ p₂ h => by
        simp only [Prod.mk.injEq] at h
        exact Sigma.ext h.1 (heq_of_eq h.2)⟩ ×ˢ
      (Finset.univ.sigma fun r : Rec => HeavyOf false r).map ⟨fun p => (p.1, p.2), fun p₁ p₂ h => by
        simp only [Prod.mk.injEq] at h
        exact Sigma.ext h.1 (heq_of_eq h.2)⟩
    let DiffVals : Finset (ZMod (sp.P ^ n)) := Pairs.image fun p => p.1.2 - p.2.2
    have hDiff_card : (DiffVals.card : ℝ) ≤
        ((R1.Den : ℝ) ^ 2 * (M_g : ℝ) ^ 2) ^ 2 * ((sp.P : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 * n) := by
      have h1 : ∀ b : Bool,
          (((Finset.univ.sigma fun r : Rec => HeavyOf b r).card : ℕ) : ℝ) ≤
            (Fintype.card Rec : ℝ) * ((sp.P : ℝ) ^ ((1 : ℝ) / 4)) ^ n := by
        intro b
        rw [Finset.card_sigma, Nat.cast_sum]
        calc ∑ r : Rec, ((HeavyOf b r).card : ℝ)
            ≤ ∑ _r : Rec, ((sp.P : ℝ) ^ ((1 : ℝ) / 4)) ^ n := Finset.sum_le_sum fun r _ => hHeavy_le b r
          _ = (Fintype.card Rec : ℝ) * ((sp.P : ℝ) ^ ((1 : ℝ) / 4)) ^ n := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hPcard : (Pairs.card : ℝ) ≤
          ((Fintype.card Rec : ℝ) * ((sp.P : ℝ) ^ ((1 : ℝ) / 4)) ^ n) ^ 2 := by
        simp only [Pairs, Finset.card_product, Finset.card_map, Nat.cast_mul]
        rw [sq]
        exact mul_le_mul (h1 true) (h1 false) (Nat.cast_nonneg _) (by positivity)
      have hDle : (DiffVals.card : ℝ) ≤ (Pairs.card : ℝ) := by exact_mod_cast Finset.card_image_le
      calc (DiffVals.card : ℝ) ≤ (Pairs.card : ℝ) := hDle
        _ ≤ ((Fintype.card Rec : ℝ) * ((sp.P : ℝ) ^ ((1 : ℝ) / 4)) ^ n) ^ 2 := hPcard
        _ = ((R1.Den : ℝ) ^ 2 * (M_g : ℝ) ^ 2) ^ 2 * ((sp.P : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 * n) := by
            rw [hcard_Rec, mul_pow, ← pow_mul, mul_comm n 2]
    have hBad_maps : ∀ μ ∈ BadMu, sp.modPi n hn (Ufn true μ - Ufn false μ) ∈ DiffVals := by
      intro μ hμ
      have hμ' := (Finset.mem_filter.mp hμ).2
      have hmemH : ∀ b : Bool, sp.modPi0 n (Ufn b μ) ∈ HeavyOf b (recFn b μ) := by
        intro b
        simp only [HeavyOf, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j hj
        have hstep := hμ' b ⟨j, hj⟩
        dsimp only [isHeavy] at hstep
        rw [sp.modPi0_castHom hj (Ufn b μ), sp.modPi0_castHom (Nat.le_succ j) (Ufn b μ)]
        have hfilt1 : (Finset.univ.filter fun ω => recFn b ω = recFn b μ).filter
            (fun ω => sp.modPi0 j (Ufn b ω) = sp.modPi0 j (Ufn b μ)) =
            Finset.univ.filter fun ω => recFn b ω = recFn b μ ∧ sp.modPi0 j (Ufn b ω) = sp.modPi0 j (Ufn b μ) := by
          ext ω; simp
        have hfilt2 : (Finset.univ.filter fun ω => recFn b ω = recFn b μ).filter
            (fun ω => sp.modPi0 (j + 1) (Ufn b ω) = sp.modPi0 (j + 1) (Ufn b μ)) =
            Finset.univ.filter fun ω => recFn b ω = recFn b μ ∧
              sp.modPi0 (j + 1) (Ufn b ω) = sp.modPi0 (j + 1) (Ufn b μ) := by
          ext ω; simp
        rw [hfilt1, hfilt2]; exact hstep
      refine Finset.mem_image.mpr ⟨((recFn true μ, sp.modPi0 n (Ufn true μ)),
          (recFn false μ, sp.modPi0 n (Ufn false μ))), ?_, ?_⟩
      · simp only [Pairs, Finset.mem_product, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ,
          true_and]
        exact ⟨⟨⟨recFn true μ, sp.modPi0 n (Ufn true μ)⟩, hmemH true, rfl⟩,
               ⟨⟨recFn false μ, sp.modPi0 n (Ufn false μ)⟩, hmemH false, rfl⟩⟩
      · simp only [SplitPrime.modPi0, hn, ↓reduceDIte, map_sub]
    have hRn_dvd : (Rn.Den : GaussianInt) ∣ A :=
      dvd_trans ⟨(R1.Den : GaussianInt), by rw [← Nat.cast_mul, mul_comm]⟩ hA_dvd
    have hBad_le_nat : BadMu.card ≤ 25 * DiffVals.card := by
      rw [Finset.card_eq_sum_card_fiberwise hBad_maps]
      calc ∑ r ∈ DiffVals, (BadMu.filter fun μ => sp.modPi n hn (Ufn true μ - Ufn false μ) = r).card
          ≤ ∑ r ∈ DiffVals, (Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ =>
              sp.modPi n hn (Ufn true μ - Ufn false μ) = r).card := by
            refine Finset.sum_le_sum fun r _ => Finset.card_le_card fun μ hμ => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hμ ⊢; exact hμ.2
        _ ≤ ∑ _r ∈ DiffVals, 25 :=
            Finset.sum_le_sum fun r _ => diff_residue_card_le sp hn Rn hRn_dvd hw ht_dvd ht_max r
        _ = 25 * DiffVals.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    calc (BadMu.card : ℝ) ≤ 25 * (DiffVals.card : ℝ) := by exact_mod_cast hBad_le_nat
      _ ≤ 25 * (((R1.Den : ℝ) ^ 2 * (M_g : ℝ) ^ 2) ^ 2 * ((sp.P : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 * n)) := by
          linarith
      _ = 25 * ((R1.Den : ℝ) ^ 2 * (M_g : ℝ) ^ 2) ^ 2 * ((sp.P : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 * n) := by ring
      _ ≤ (1 / 3 : ℝ) * (Fintype.card (ZMod (sp.P ^ n))ˣ : ℝ) := h_heavy_small
  have hLight_total :
      (2 / 3 : ℝ) * (Fintype.card (ZMod (sp.P ^ n))ˣ : ℝ) ≤
        ∑ b : Bool, ∑ s : Fin n,
          ((Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ => ¬ isHeavy b s μ).card : ℝ) := by
    have hgood : ∀ μ : (ZMod (sp.P ^ n))ˣ, μ ∉ BadMu →
        (1 : ℝ) ≤ ∑ b : Bool, ∑ s : Fin n, if ¬ isHeavy b s μ then (1 : ℝ) else 0 := by
      intro μ hμ
      simp only [BadMu, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hμ
      obtain ⟨b₀, s₀, hlight⟩ := hμ
      have hite_nn : ∀ (b : Bool) (s : Fin n), (0 : ℝ) ≤ if ¬ isHeavy b s μ then (1 : ℝ) else 0 :=
        fun b s => by split_ifs <;> norm_num
      calc (1 : ℝ) = (if ¬ isHeavy b₀ s₀ μ then (1 : ℝ) else 0) := by simp [hlight]
        _ ≤ ∑ s : Fin n, if ¬ isHeavy b₀ s μ then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun s : Fin n => if ¬ isHeavy b₀ s μ then (1 : ℝ) else 0)
              (fun s _ => hite_nn b₀ s) (Finset.mem_univ s₀)
        _ ≤ ∑ b : Bool, ∑ s : Fin n, if ¬ isHeavy b s μ then (1 : ℝ) else 0 :=
            Finset.single_le_sum
              (f := fun b : Bool => ∑ s : Fin n, if ¬ isHeavy b s μ then (1 : ℝ) else 0)
              (fun b _ => Finset.sum_nonneg fun s _ => hite_nn b s) (Finset.mem_univ b₀)
    have hsum_swap :
        ∑ b : Bool, ∑ s : Fin n,
            ((Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ => ¬ isHeavy b s μ).card : ℝ) =
          ∑ μ : (ZMod (sp.P ^ n))ˣ, ∑ b : Bool, ∑ s : Fin n,
            if ¬ isHeavy b s μ then (1 : ℝ) else 0 := by
      have h1 : ∀ (b : Bool) (s : Fin n),
          ((Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ => ¬ isHeavy b s μ).card : ℝ) =
          ∑ μ : (ZMod (sp.P ^ n))ˣ, if ¬ isHeavy b s μ then (1 : ℝ) else 0 := by
        intro b s; rw [Finset.card_filter, Nat.cast_sum]; simp
      simp_rw [h1]
      trans ∑ b : Bool, ∑ μ : (ZMod (sp.P ^ n))ˣ, ∑ s : Fin n, if ¬ isHeavy b s μ then (1 : ℝ) else 0
      · exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hsum_swap]
    have hcomp : ((Finset.univ \ BadMu).card : ℝ) + (BadMu.card : ℝ) =
        (Fintype.card (ZMod (sp.P ^ n))ˣ : ℝ) := by
      have hnat : (Finset.univ \ BadMu).card + BadMu.card = Fintype.card (ZMod (sp.P ^ n))ˣ := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ BadMu), Finset.card_univ]
      exact_mod_cast hnat
    calc (2 / 3 : ℝ) * (Fintype.card (ZMod (sp.P ^ n))ˣ : ℝ)
        ≤ ((Finset.univ \ BadMu).card : ℝ) := by linarith
      _ = ∑ _μ ∈ Finset.univ \ BadMu, (1 : ℝ) := by simp
      _ ≤ ∑ μ ∈ Finset.univ \ BadMu, ∑ b : Bool, ∑ s : Fin n,
            if ¬ isHeavy b s μ then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun μ hμ => hgood μ (Finset.mem_sdiff.mp hμ).2
      _ ≤ ∑ μ : (ZMod (sp.P ^ n))ˣ, ∑ b : Bool, ∑ s : Fin n,
            if ¬ isHeavy b s μ then (1 : ℝ) else 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun μ =>
            Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun s _ => by split_ifs <;> norm_num
  have hsum_bs : ∀ (b : Bool) (s : Fin n),
      ((sp.P - 1 : ℕ) : ℝ) *
          ((ε / 32) * ((Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ => ¬ isHeavy b s μ).card : ℝ) -
            Real.sqrt 2 * (sp.P : ℝ) ^ (-(1 : ℝ) / 8) * (Fintype.card (ZMod (sp.P ^ n))ˣ : ℝ)) ≤
        ∑ ν : (ZMod (sp.P ^ 1))ˣ,
          ((Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ =>
            Hits (ε / 4) (R1.rot ν * sp.theta ^ (s.val + 1 + t) * Rn.rot μ) (Xpt b)).card : ℝ) := by
    intro b s
    have : NeZero (sp.P ^ s.val) := sp.neZero_P_pow s.val
    let key : (ZMod (sp.P ^ n))ˣ → Rec × ZMod (sp.P ^ s.val) := fun μ =>
      (recFn b μ, sp.modPi0 s.val (Ufn b μ))
    have hMg_ge : 32 / ε ≤ (M_g : ℝ) := Nat.le_ceil _
    have hsum_f := Finset.sum_le_sum (s := (Finset.univ : Finset (Rec × ZMod (sp.P ^ s.val))))
      fun p _ => lem_pair_fiber sp hε0 hε1 hP_large R1 hn Rn M_g hMg_pos hMg_ge t (Xpt b) s p.1 p.2
    dsimp only at hsum_f
    have hE_sum : ∑ p : Rec × ZMod (sp.P ^ s.val),
        ((Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ =>
          recFn b μ = p.1 ∧ sp.modPi0 s.val (Ufn b μ) = p.2).card : ℝ) =
        (Fintype.card (ZMod (sp.P ^ n))ˣ : ℝ) := by
      have hnat := Finset.card_eq_sum_card_fiberwise (f := key)
        (s := (Finset.univ : Finset (ZMod (sp.P ^ n))ˣ))
        (t := (Finset.univ : Finset (Rec × ZMod (sp.P ^ s.val)))) (fun _ _ => Finset.mem_univ _)
      have hEq : ∑ p : Rec × ZMod (sp.P ^ s.val),
          (Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ => key μ = p).card =
          Fintype.card (ZMod (sp.P ^ n))ˣ := by simpa using hnat.symm
      have hcongr : ∀ p : Rec × ZMod (sp.P ^ s.val),
          (Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ =>
            recFn b μ = p.1 ∧ sp.modPi0 s.val (Ufn b μ) = p.2) =
          Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ => key μ = p := fun p => by
        ext μ; simp [key, Prod.ext_iff]
      simp_rw [hcongr]; exact_mod_cast hEq
    have hL_sum : ∑ p : Rec × ZMod (sp.P ^ s.val),
        (((Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ =>
          recFn b μ = p.1 ∧ sp.modPi0 s.val (Ufn b μ) = p.2).filter fun μ =>
            ((Finset.univ.filter fun μ' : (ZMod (sp.P ^ n))ˣ =>
              recFn b μ' = p.1 ∧ sp.modPi0 (s.val + 1) (Ufn b μ') = sp.modPi0 (s.val + 1) (Ufn b μ)).card : ℝ) ≤
            ((Finset.univ.filter fun μ' : (ZMod (sp.P ^ n))ˣ =>
              recFn b μ' = p.1 ∧ sp.modPi0 s.val (Ufn b μ') = p.2).card : ℝ) *
              (sp.P : ℝ) ^ (-(1 : ℝ) / 4)).card : ℝ) =
        ((Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ => ¬ isHeavy b s μ).card : ℝ) := by
      have hnat := Finset.card_eq_sum_card_fiberwise (f := key)
        (s := Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ => ¬ isHeavy b s μ)
        (t := (Finset.univ : Finset (Rec × ZMod (sp.P ^ s.val)))) (fun _ _ => Finset.mem_univ _)
      have hcongr : ∀ p : Rec × ZMod (sp.P ^ s.val),
          ((Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ =>
            recFn b μ = p.1 ∧ sp.modPi0 s.val (Ufn b μ) = p.2).filter fun μ =>
              ((Finset.univ.filter fun μ' : (ZMod (sp.P ^ n))ˣ =>
                recFn b μ' = p.1 ∧ sp.modPi0 (s.val + 1) (Ufn b μ') = sp.modPi0 (s.val + 1) (Ufn b μ)).card : ℝ) ≤
              ((Finset.univ.filter fun μ' : (ZMod (sp.P ^ n))ˣ =>
                recFn b μ' = p.1 ∧ sp.modPi0 s.val (Ufn b μ') = p.2).card : ℝ) *
                (sp.P : ℝ) ^ (-(1 : ℝ) / 4)) =
          (Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ => ¬ isHeavy b s μ).filter
            fun μ => key μ = p := fun p => by
        ext μ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, key, Prod.ext_iff, isHeavy, not_lt]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨?_, h1, h2⟩
          rw [h1, h2]; exact h3
        · rintro ⟨h3, h1, h2⟩
          refine ⟨⟨h1, h2⟩, ?_⟩
          rw [← h1, ← h2]; exact h3
      simp_rw [hcongr]; exact_mod_cast hnat.symm
    have hR_sum : ∀ ν : (ZMod (sp.P ^ 1))ˣ,
        ∑ p : Rec × ZMod (sp.P ^ s.val),
          (((Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ =>
            recFn b μ = p.1 ∧ sp.modPi0 s.val (Ufn b μ) = p.2).filter fun μ =>
              Hits (ε / 4) (R1.rot ν * sp.theta ^ (s.val + 1 + t) * Rn.rot μ) (Xpt b)).card : ℝ) =
        ((Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ =>
          Hits (ε / 4) (R1.rot ν * sp.theta ^ (s.val + 1 + t) * Rn.rot μ) (Xpt b)).card : ℝ) := by
      intro ν
      have hnat := Finset.card_eq_sum_card_fiberwise (f := key)
        (s := Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ =>
          Hits (ε / 4) (R1.rot ν * sp.theta ^ (s.val + 1 + t) * Rn.rot μ) (Xpt b))
        (t := (Finset.univ : Finset (Rec × ZMod (sp.P ^ s.val)))) (fun _ _ => Finset.mem_univ _)
      have hcongr : ∀ p : Rec × ZMod (sp.P ^ s.val),
          ((Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ =>
            recFn b μ = p.1 ∧ sp.modPi0 s.val (Ufn b μ) = p.2).filter fun μ =>
              Hits (ε / 4) (R1.rot ν * sp.theta ^ (s.val + 1 + t) * Rn.rot μ) (Xpt b)) =
          (Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ =>
            Hits (ε / 4) (R1.rot ν * sp.theta ^ (s.val + 1 + t) * Rn.rot μ) (Xpt b)).filter
            fun μ => key μ = p := fun p => by
        ext μ; simp [key, Prod.ext_iff, and_comm]
      simp_rw [hcongr]; exact_mod_cast hnat.symm
    have hsum_f' :
        ∑ p : Rec × ZMod (sp.P ^ s.val),
          ((sp.P - 1 : ℕ) : ℝ) *
            ((ε / 32) *
                (((Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ =>
                    recFn b μ = p.1 ∧ sp.modPi0 s.val (Ufn b μ) = p.2).filter fun μ =>
                      ((Finset.univ.filter fun μ' : (ZMod (sp.P ^ n))ˣ =>
                        recFn b μ' = p.1 ∧
                          sp.modPi0 (s.val + 1) (Ufn b μ') = sp.modPi0 (s.val + 1) (Ufn b μ)).card : ℝ) ≤
                      ((Finset.univ.filter fun μ' : (ZMod (sp.P ^ n))ˣ =>
                        recFn b μ' = p.1 ∧ sp.modPi0 s.val (Ufn b μ') = p.2).card : ℝ) *
                        (sp.P : ℝ) ^ (-(1 : ℝ) / 4)).card : ℝ) -
              Real.sqrt 2 * (sp.P : ℝ) ^ (-(1 : ℝ) / 8) *
                ((Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ =>
                  recFn b μ = p.1 ∧ sp.modPi0 s.val (Ufn b μ) = p.2).card : ℝ)) ≤
        ∑ p : Rec × ZMod (sp.P ^ s.val), ∑ ν : (ZMod (sp.P ^ 1))ˣ,
          (((Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ =>
            recFn b μ = p.1 ∧ sp.modPi0 s.val (Ufn b μ) = p.2).filter fun μ =>
              Hits (ε / 4) (R1.rot ν * sp.theta ^ (s.val + 1 + t) * Rn.rot μ) (Xpt b)).card : ℝ) :=
      hsum_f
    rw [Finset.sum_comm] at hsum_f'
    simp_rw [hR_sum] at hsum_f'
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hL_sum, hE_sum] at hsum_f'
    exact hsum_f'
  have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset Bool)) fun b _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun s _ => hsum_bs b s
  have hcard1 : Fintype.card (ZMod (sp.P ^ 1))ˣ = sp.P - 1 := by
    rw [Fintype.card_congr (Units.mapEquiv (ZMod.ringEquivCongr (pow_one sp.P)).toMulEquiv).toEquiv,
      ZMod.card_units_eq_totient, Nat.totient_prime sp.hP]
  have hrhs_eq :
      ∑ b : Bool, ∑ s : Fin n, ∑ ν : (ZMod (sp.P ^ 1))ˣ,
          ((Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ =>
            Hits (ε / 4) (R1.rot ν * sp.theta ^ (s.val + 1 + t) * Rn.rot μ) (Xpt b)).card : ℝ) =
      ((Finset.univ.filter fun q : Bool × Fin n × (ZMod (sp.P ^ n))ˣ × (ZMod (sp.P ^ 1))ˣ =>
          Hits (ε / 4) (R1.rot q.2.2.2 * sp.theta ^ (q.2.1.val + 1 + t) * Rn.rot q.2.2.1)
            (if q.1 then x else y)).card : ℝ) := by
    have h1 : ∀ (b : Bool) (s : Fin n) (ν : (ZMod (sp.P ^ 1))ˣ),
        ((Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ =>
          Hits (ε / 4) (R1.rot ν * sp.theta ^ (s.val + 1 + t) * Rn.rot μ) (Xpt b)).card : ℝ) =
        ∑ μ : (ZMod (sp.P ^ n))ˣ,
          if Hits (ε / 4) (R1.rot ν * sp.theta ^ (s.val + 1 + t) * Rn.rot μ) (Xpt b) then (1 : ℝ) else 0 := by
      intro b s ν; rw [Finset.card_filter, Nat.cast_sum]; simp
    simp_rw [h1]
    have h2 : ∀ (b : Bool) (s : Fin n),
        ∑ ν : (ZMod (sp.P ^ 1))ˣ, ∑ μ : (ZMod (sp.P ^ n))ˣ,
          (if Hits (ε / 4) (R1.rot ν * sp.theta ^ (s.val + 1 + t) * Rn.rot μ) (Xpt b) then (1 : ℝ) else 0) =
        ∑ μ : (ZMod (sp.P ^ n))ˣ, ∑ ν : (ZMod (sp.P ^ 1))ˣ,
          (if Hits (ε / 4) (R1.rot ν * sp.theta ^ (s.val + 1 + t) * Rn.rot μ) (Xpt b) then (1 : ℝ) else 0) :=
      fun b s => Finset.sum_comm
    simp_rw [h2]
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Xpt]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_prod_type]
  rw [hrhs_eq] at hsum_all
  simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul] at hsum_all
  rw [hcard1]
  have hP1_nn : (0 : ℝ) ≤ ((sp.P - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hMu_nn : (0 : ℝ) ≤ (Fintype.card (ZMod (sp.P ^ n))ˣ : ℝ) := Nat.cast_nonneg _
  have hcoeff : ε / (192 * (n : ℝ)) * (2 * (n : ℝ)) = ε / 96 := by
    field_simp [hn_pos.ne']; ring
  have herr2 : 2 * (n : ℝ) * (Real.sqrt 2 * (sp.P : ℝ) ^ (-(1 : ℝ) / 8)) ≤ ε / 96 := by
    have hmul := mul_le_mul_of_nonneg_left h_err_small (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
    have h96 : 2 * (n : ℝ) * (ε / (192 * (n : ℝ))) = ε / 96 := by field_simp [hn_pos.ne']; ring
    linarith only [hmul, h96]
  have hinner : (ε / 96) * (Fintype.card (ZMod (sp.P ^ n))ˣ : ℝ) ≤
      (ε / 32) * (∑ b : Bool, ∑ s : Fin n,
          ((Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ => ¬ isHeavy b s μ).card : ℝ)) -
        2 * ((n : ℝ) * (Real.sqrt 2 * (sp.P : ℝ) ^ (-(1 : ℝ) / 8) *
          (Fintype.card (ZMod (sp.P ^ n))ˣ : ℝ))) := by
    have h1 := mul_le_mul_of_nonneg_left hLight_total (by positivity : (0 : ℝ) ≤ ε / 32)
    have h2 := mul_le_mul_of_nonneg_right herr2 hMu_nn
    linarith only [h1, h2]
  have hmain_step :
      (ε / (192 * (n : ℝ))) * (2 * (n : ℝ) * (Fintype.card (ZMod (sp.P ^ n))ˣ : ℝ) *
          ((sp.P - 1 : ℕ) : ℝ)) ≤
      ((sp.P - 1 : ℕ) : ℝ) *
        ((ε / 32) * (∑ b : Bool, ∑ s : Fin n,
            ((Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ => ¬ isHeavy b s μ).card : ℝ)) -
          2 * ((n : ℝ) * (Real.sqrt 2 * (sp.P : ℝ) ^ (-(1 : ℝ) / 8) *
            (Fintype.card (ZMod (sp.P ^ n))ˣ : ℝ)))) := by
    calc (ε / (192 * (n : ℝ))) * (2 * (n : ℝ) * (Fintype.card (ZMod (sp.P ^ n))ˣ : ℝ) *
            ((sp.P - 1 : ℕ) : ℝ))
        = ((sp.P - 1 : ℕ) : ℝ) * ((ε / (192 * (n : ℝ)) * (2 * (n : ℝ))) *
            (Fintype.card (ZMod (sp.P ^ n))ˣ : ℝ)) := by ring
      _ = ((sp.P - 1 : ℕ) : ℝ) * ((ε / 96) * (Fintype.card (ZMod (sp.P ^ n))ˣ : ℝ)) := by
          rw [hcoeff]
      _ ≤ _ := mul_le_mul_of_nonneg_left hinner hP1_nn
  have hsum_all' :
      ((sp.P - 1 : ℕ) : ℝ) *
        ((ε / 32) * (∑ b : Bool, ∑ s : Fin n,
            ((Finset.univ.filter fun μ : (ZMod (sp.P ^ n))ˣ => ¬ isHeavy b s μ).card : ℝ)) -
          2 * ((n : ℝ) * (Real.sqrt 2 * (sp.P : ℝ) ^ (-(1 : ℝ) / 8) *
            (Fintype.card (ZMod (sp.P ^ n))ˣ : ℝ)))) ≤
      ((Finset.univ.filter fun q : Bool × Fin n × (ZMod (sp.P ^ n))ˣ × (ZMod (sp.P ^ 1))ˣ =>
          Hits (ε / 4) (R1.rot q.2.2.2 * sp.theta ^ (q.2.1.val + 1 + t) * Rn.rot q.2.2.1)
            (if q.1 then x else y)).card : ℝ) := by
    convert hsum_all using 1; push_cast; ring
  exact hmain_step.trans hsum_all'

/-! ## Part 5: Pairing, Periodicity, and `lem_spacing` -/

/-- Pointwise hit-probability lower bound for `lem_spacing`: any point `z` lacking a `γ = ϖ^T`
rational approximation at scale `H₀ = 10 * RPhi.Den^2` is hit at half-width `ε / 4` by a uniform
rotation from `Ω` with probability at least `ε / (384 * n * T)`. -/
private lemma lem_spacing_hit_prob (sp : SplitPrime) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hP_large : 1 / (sp.P : ℝ) ≤ ε / 64)
    (R1 : sp.UnitReps 1 le_rfl) {n : ℕ} (hn : 1 ≤ n) (Rn : sp.UnitReps n hn)
    (h_heavy_small :
      letI : NeZero (sp.P ^ n) := sp.neZero_P_pow n
      25 * ((R1.Den : ℝ) ^ 2 * ((Nat.ceil (32 / ε) : ℕ) : ℝ) ^ 2) ^ 2 *
          ((sp.P : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 * n) ≤
        (1 / 3 : ℝ) * ((Fintype.card (ZMod (sp.P ^ n))ˣ : ℕ) : ℝ))
    (h_err_small : Real.sqrt 2 * (sp.P : ℝ) ^ (-(1 : ℝ) / 8) ≤ ε / (192 * (n : ℝ)))
    {a₀ : ℕ} (ha₀ : 1 ≤ a₀) (RPhi : sp.UnitReps a₀ ha₀)
    (hPhi_large :
      letI : NeZero (sp.P ^ a₀) := sp.neZero_P_pow a₀
      8 * (R1.Den * Rn.Den) ^ 2 ≤ Fintype.card (ZMod (sp.P ^ a₀))ˣ)
    {T : ℕ} (hT : 1 ≤ T) {z : ℂ}
    (hno_approx : ∀ (a : GaussianInt) (b : ℕ),
      1 ≤ b → b ≤ 10 * RPhi.Den ^ 2 → sp.pi ^ T ∣ a →
        ((10 * RPhi.Den ^ 2 : ℕ) : ℝ) < ‖z - gaussToC a / (b : ℂ)‖) :
    letI : NeZero (sp.P ^ a₀) := sp.neZero_P_pow a₀
    letI : NeZero (sp.P ^ n) := sp.neZero_P_pow n
    letI : NeZero (sp.P ^ 1) := sp.neZero_P_pow 1
    let Ω := (ZMod (sp.P ^ a₀))ˣ × Fin T × Fin n × (ZMod (sp.P ^ n))ˣ × (ZMod (sp.P ^ 1))ˣ
    let rotOf : Ω → ℂ := fun ω =>
      R1.rot ω.2.2.2.2 * sp.theta ^ (ω.2.2.1.val + 1 + ω.2.1.val) * Rn.rot ω.2.2.2.1 * RPhi.rot ω.1
    (ε / (384 * (n : ℝ) * (T : ℝ))) * (Fintype.card Ω : ℝ) ≤
      ((Finset.univ.filter fun ω : Ω => Hits (ε / 4) (rotOf ω) z).card : ℝ) := by
  have : NeZero (sp.P ^ a₀) := sp.neZero_P_pow a₀
  have : NeZero (sp.P ^ n) := sp.neZero_P_pow n
  have : NeZero (sp.P ^ 1) := sp.neZero_P_pow 1
  have : NeZero (R1.Den * Rn.Den) :=
    ⟨Nat.mul_ne_zero (by have := R1.hDen_pos; omega) (by have := Rn.hDen_pos; omega)⟩
  dsimp only
  let Ω := (ZMod (sp.P ^ a₀))ˣ × Fin T × Fin n × (ZMod (sp.P ^ n))ˣ × (ZMod (sp.P ^ 1))ˣ
  let rotOf : Ω → ℂ := fun ω =>
    R1.rot ω.2.2.2.2 * sp.theta ^ (ω.2.2.1.val + 1 + ω.2.1.val) * Rn.rot ω.2.2.2.1 * RPhi.rot ω.1
  show (ε / (384 * (n : ℝ) * (T : ℝ))) * (Fintype.card Ω : ℝ) ≤
    ((Finset.univ.filter fun ω : Ω => Hits (ε / 4) (rotOf ω) z).card : ℝ)
  let Grp := ZMod (R1.Den * Rn.Den) × ZMod (R1.Den * Rn.Den) × Bool × Bool
  let grp : (ZMod (sp.P ^ a₀))ˣ → Grp := fun φ =>
    let w := RPhi.rot φ * z
    let u := roundG w
    let e := w - gaussToC u
    ((u.re : ZMod (R1.Den * Rn.Den)), (u.im : ZMod (R1.Den * Rn.Den)),
      decide (0 ≤ e.re), decide (0 ≤ e.im))
  obtain ⟨Paired, mate, hmate, hPcard⟩ := exists_fiber_pairing grp
  have hcard_Grp : Fintype.card Grp = 4 * (R1.Den * Rn.Den) ^ 2 := by
    simp only [Grp, Fintype.card_prod, ZMod.card, Fintype.card_bool]; ring
  have hPaired_ge : (Fintype.card (ZMod (sp.P ^ a₀))ˣ : ℝ) ≤ 2 * (Paired.card : ℝ) := by
    have hnat : Fintype.card (ZMod (sp.P ^ a₀))ˣ ≤ 2 * Paired.card := by
      rw [hcard_Grp] at hPcard; omega
    exact_mod_cast hnat
  let F : (ZMod (sp.P ^ a₀))ˣ → ℝ := fun φ =>
    ∑ t : Fin T, ∑ s : Fin n, ∑ μ : (ZMod (sp.P ^ n))ˣ, ∑ ν : (ZMod (sp.P ^ 1))ˣ,
      if Hits (ε / 4) (rotOf (φ, t, s, μ, ν)) z then (1 : ℝ) else 0
  have hHits_eq_sum :
      ((Finset.univ.filter fun ω : Ω => Hits (ε / 4) (rotOf ω) z).card : ℝ) =
        ∑ φ : (ZMod (sp.P ^ a₀))ˣ, F φ := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_prod_type]
  have hF_nn : ∀ φ, 0 ≤ F φ := fun φ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hpair_bound : ∀ φ ∈ Paired,
      (ε / (192 * (n : ℝ))) *
          (2 * (n : ℝ) * (Fintype.card (ZMod (sp.P ^ n))ˣ : ℝ) *
            (Fintype.card (ZMod (sp.P ^ 1))ˣ : ℝ)) ≤
        F φ + F (mate φ) := by
    intro φ hφ
    obtain ⟨_, _, hne, hgrp⟩ := hmate φ hφ
    let φ' := mate φ
    let w₁ := RPhi.rot φ * z
    let w₂ := RPhi.rot φ' * z
    let u₁ := roundG w₁
    let u₂ := roundG w₂
    let A : GaussianInt := u₁ - u₂
    have hBD_dvd : ((R1.Den * Rn.Den : ℕ) : GaussianInt) ∣ A := by
      have hre : ((u₁.re : ℤ) : ZMod (R1.Den * Rn.Den)) = ((u₂.re : ℤ) : ZMod (R1.Den * Rn.Den)) :=
        (congr_arg Prod.fst hgrp).symm
      have him : ((u₁.im : ℤ) : ZMod (R1.Den * Rn.Den)) = ((u₂.im : ℤ) : ZMod (R1.Den * Rn.Den)) :=
        (congr_arg (fun p => p.2.1) hgrp).symm
      have hdre : ((R1.Den * Rn.Den : ℕ) : ℤ) ∣ (u₁.re - u₂.re) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hre, sub_self]
      have hdim : ((R1.Den * Rn.Den : ℕ) : ℤ) ∣ (u₁.im - u₂.im) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [him, sub_self]
      obtain ⟨qr, hqr⟩ := hdre
      obtain ⟨qi, hqi⟩ := hdim
      refine ⟨⟨qr, qi⟩, ?_⟩
      ext
      · change u₁.re - u₂.re = ((R1.Den * Rn.Den : ℕ) : ℤ) * qr + (-1) * 0 * qi; linarith
      · change u₁.im - u₂.im = ((R1.Den * Rn.Den : ℕ) : ℤ) * qi + 0 * qr; linarith
    have hw_le : ‖w₁ - w₂ - gaussToC A‖ ≤ 1 := by
      have hsr : (0 ≤ (w₁ - gaussToC u₁).re) ↔ (0 ≤ (w₂ - gaussToC u₂).re) := by
        have hdec := (congr_arg (fun p => p.2.2.1) hgrp).symm
        simpa [grp, w₁, w₂, u₁, u₂, decide_eq_decide] using hdec
      have hsi : (0 ≤ (w₁ - gaussToC u₁).im) ↔ (0 ≤ (w₂ - gaussToC u₂).im) := by
        have hdec := (congr_arg (fun p => p.2.2.2) hgrp).symm
        simpa [grp, w₁, w₂, u₁, u₂, decide_eq_decide] using hdec
      have heq : w₁ - w₂ - gaussToC A = (w₁ - gaussToC u₁) - (w₂ - gaussToC u₂) := by
        simp only [A, map_sub]; ring
      rw [heq]
      exact quadrant_diff_norm_le_one
        (by simpa [u₁] using abs_re_sub_roundG w₁)
        (by simpa [u₁] using abs_im_sub_roundG w₁)
        (by simpa [u₂] using abs_re_sub_roundG w₂)
        (by simpa [u₂] using abs_im_sub_roundG w₂) hsr hsi
    have hnot_dvd : ¬ (sp.pi ^ T ∣ A) := by
      intro hdvd
      have hw' : ‖(RPhi.rot φ - RPhi.rot φ') * z - gaussToC A‖ ≤ 1 := by
        simpa [w₁, w₂, sub_mul] using hw_le
      obtain ⟨a, b, hb1, hb2, hγa, hnorm⟩ :=
        exists_approx_of_pair_dvd sp ha₀ RPhi hne.symm hdvd hw'
      exact not_lt.mpr hnorm (hno_approx a b hb1 hb2 hγa)
    obtain ⟨t₀, ht_dvd, ht_max⟩ := exists_max_pow_dvd sp A T hnot_dvd
    have hlp := lem_pair sp hε0 hε1 hP_large R1 hn Rn h_heavy_small h_err_small
      hBD_dvd hw_le ht_dvd ht_max
    have hrhs_le :
        ((Finset.univ.filter fun q : Bool × Fin n × (ZMod (sp.P ^ n))ˣ × (ZMod (sp.P ^ 1))ˣ =>
            Hits (ε / 4) (R1.rot q.2.2.2 * sp.theta ^ (q.2.1.val + 1 + t₀.val) * Rn.rot q.2.2.1)
              (if q.1 then w₁ else w₂)).card : ℝ) ≤
          F φ + F φ' := by
      rw [Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hterm : ∀ (ψ : (ZMod (sp.P ^ a₀))ˣ),
          (∑ q : Fin n × (ZMod (sp.P ^ n))ˣ × (ZMod (sp.P ^ 1))ˣ,
            if Hits (ε / 4) (R1.rot q.2.2 * sp.theta ^ (q.1.val + 1 + t₀.val) * Rn.rot q.2.1)
              (RPhi.rot ψ * z) then (1 : ℝ) else 0) ≤ F ψ := by
        intro ψ
        have hconv : (∑ q : Fin n × (ZMod (sp.P ^ n))ˣ × (ZMod (sp.P ^ 1))ˣ,
            if Hits (ε / 4) (R1.rot q.2.2 * sp.theta ^ (q.1.val + 1 + t₀.val) * Rn.rot q.2.1)
              (RPhi.rot ψ * z) then (1 : ℝ) else 0) =
            ∑ s : Fin n, ∑ μ : (ZMod (sp.P ^ n))ˣ, ∑ ν : (ZMod (sp.P ^ 1))ˣ,
              if Hits (ε / 4) (rotOf (ψ, t₀, s, μ, ν)) z then (1 : ℝ) else 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
          have hiff : Hits (ε / 4) (R1.rot ν * sp.theta ^ (s.val + 1 + t₀.val) * Rn.rot μ)
              (RPhi.rot ψ * z) ↔ Hits (ε / 4) (rotOf (ψ, t₀, s, μ, ν)) z := by
            simp only [Hits, rotOf, mul_assoc, norm_mul, RPhi.norm_rot ψ, mul_one]
          simp only [hiff]
        rw [hconv]
        exact Finset.single_le_sum
          (f := fun t : Fin T => ∑ s : Fin n, ∑ μ : (ZMod (sp.P ^ n))ˣ, ∑ ν : (ZMod (sp.P ^ 1))ˣ,
            if Hits (ε / 4) (rotOf (ψ, t, s, μ, ν)) z then (1 : ℝ) else 0)
          (fun t _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
          (Finset.mem_univ t₀)
      simpa only [↓reduceIte, Bool.false_eq_true] using add_le_add (hterm φ) (hterm φ')
    exact hlp.trans hrhs_le
  have hsum_paired := Finset.sum_le_sum hpair_bound
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at hsum_paired
  have hsum_mate : ∑ φ ∈ Paired, F (mate φ) = ∑ φ ∈ Paired, F φ := by
    refine Finset.sum_bij (fun φ _ => mate φ) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun φ hφ => (hmate φ hφ).1
    · intro φ₁ hφ₁ φ₂ hφ₂ hEq
      have h1 := (hmate φ₁ hφ₁).2.1
      have h2 := (hmate φ₂ hφ₂).2.1
      rw [← h1, ← h2, hEq]
    · intro ψ hψ
      exact ⟨mate ψ, (hmate ψ hψ).1, (hmate ψ hψ).2.1⟩
  rw [hsum_mate, ← two_mul] at hsum_paired
  have hsum_le_all : ∑ φ ∈ Paired, F φ ≤ ∑ φ : (ZMod (sp.P ^ a₀))ˣ, F φ :=
    Finset.sum_le_univ_sum_of_nonneg hF_nn
  have hcard_Ω : (Fintype.card Ω : ℝ) =
      (Fintype.card (ZMod (sp.P ^ a₀))ˣ : ℝ) * (T : ℝ) * (n : ℝ) *
        (Fintype.card (ZMod (sp.P ^ n))ˣ : ℝ) * (Fintype.card (ZMod (sp.P ^ 1))ˣ : ℝ) := by
    simp only [Ω, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hscale :
      2 * ((ε / (384 * (n : ℝ) * (T : ℝ))) * (Fintype.card Ω : ℝ)) =
        ((Fintype.card (ZMod (sp.P ^ a₀))ˣ : ℝ) / 2) *
          ((ε / (192 * (n : ℝ))) *
            (2 * (n : ℝ) * (Fintype.card (ZMod (sp.P ^ n))ˣ : ℝ) *
              (Fintype.card (ZMod (sp.P ^ 1))ˣ : ℝ))) := by
    rw [hcard_Ω]
    field_simp [hn_pos.ne', hT_pos.ne']
    ring
  have hcoeff_nn : (0 : ℝ) ≤ (ε / (192 * (n : ℝ))) *
      (2 * (n : ℝ) * (Fintype.card (ZMod (sp.P ^ n))ˣ : ℝ) *
        (Fintype.card (ZMod (sp.P ^ 1))ˣ : ℝ)) := by positivity
  have hstep1 :
      ((Fintype.card (ZMod (sp.P ^ a₀))ˣ : ℝ) / 2) *
          ((ε / (192 * (n : ℝ))) *
            (2 * (n : ℝ) * (Fintype.card (ZMod (sp.P ^ n))ˣ : ℝ) *
              (Fintype.card (ZMod (sp.P ^ 1))ˣ : ℝ))) ≤
        (Paired.card : ℝ) *
          ((ε / (192 * (n : ℝ))) *
            (2 * (n : ℝ) * (Fintype.card (ZMod (sp.P ^ n))ˣ : ℝ) *
              (Fintype.card (ZMod (sp.P ^ 1))ˣ : ℝ))) :=
    mul_le_mul_of_nonneg_right (by linarith only [hPaired_ge]) hcoeff_nn
  rw [hHits_eq_sum]
  linarith only [hscale, hstep1, hsum_paired, hsum_le_all]

/-- Discretization and periodicity wrapper for `lem_spacing`: reduces the plane modulo the common
denominator `J`, selects one representative per occupied cell of diameter at most `ε / 2`, and
invokes `exists_hitting_finset_log`. -/
private lemma lem_spacing_core (sp : SplitPrime) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hP_large : 1 / (sp.P : ℝ) ≤ ε / 64)
    (R1 : sp.UnitReps 1 le_rfl) {n : ℕ} (hn : 1 ≤ n) (Rn : sp.UnitReps n hn)
    (h_heavy_small :
      letI : NeZero (sp.P ^ n) := sp.neZero_P_pow n
      25 * ((R1.Den : ℝ) ^ 2 * ((Nat.ceil (32 / ε) : ℕ) : ℝ) ^ 2) ^ 2 *
          ((sp.P : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 * n) ≤
        (1 / 3 : ℝ) * ((Fintype.card (ZMod (sp.P ^ n))ˣ : ℕ) : ℝ))
    (h_err_small : Real.sqrt 2 * (sp.P : ℝ) ^ (-(1 : ℝ) / 8) ≤ ε / (192 * (n : ℝ)))
    {a₀ : ℕ} (ha₀ : 1 ≤ a₀) (RPhi : sp.UnitReps a₀ ha₀)
    (hPhi_large :
      letI : NeZero (sp.P ^ a₀) := sp.neZero_P_pow a₀
      8 * (R1.Den * Rn.Den) ^ 2 ≤ Fintype.card (ZMod (sp.P ^ a₀))ˣ)
    {T : ℕ} (hT : 1 ≤ T) :
    let J := R1.Den * Rn.Den * RPhi.Den * sp.P ^ (n + T)
    let M_net := Nat.ceil (4 * (J : ℝ) / ε)
    ∃ U : Finset ℂ,
      (∀ u ∈ U, ‖u‖ = 1) ∧
      U.card ≤ Nat.ceil ((Real.log ((M_net ^ 2 : ℕ) : ℝ) + 1 + 1) /
        (ε / (384 * (n : ℝ) * (T : ℝ)))) ∧
      ∀ z : ℂ, (∀ u ∈ U, ¬ Hits ε u z) →
        ∃ (a : GaussianInt) (b : ℕ),
          1 ≤ b ∧ b ≤ 10 * RPhi.Den ^ 2 ∧ sp.pi ^ T ∣ a ∧
          ‖z - gaussToC a / (b : ℂ)‖ ≤ ((10 * RPhi.Den ^ 2 : ℕ) : ℝ) := by
  have : NeZero (sp.P ^ a₀) := sp.neZero_P_pow a₀
  have : NeZero (sp.P ^ n) := sp.neZero_P_pow n
  have : NeZero (sp.P ^ 1) := sp.neZero_P_pow 1
  dsimp only
  let H₀ : ℕ := 10 * RPhi.Den ^ 2
  let J : ℕ := R1.Den * Rn.Den * RPhi.Den * sp.P ^ (n + T)
  have hJ_pos : 0 < J :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos R1.hDen_pos Rn.hDen_pos) RPhi.hDen_pos)
      (pow_pos sp.hP.pos _)
  have hJ_posR : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ_pos
  let M_net : ℕ := Nat.ceil (4 * (J : ℝ) / ε)
  have hMnet_pos : 0 < M_net := Nat.ceil_pos.mpr (by positivity)
  have hMnet_posR : (0 : ℝ) < (M_net : ℝ) := by exact_mod_cast hMnet_pos
  have hMnet_ge : 4 * (J : ℝ) / ε ≤ (M_net : ℝ) := Nat.le_ceil _
  let Ω := (ZMod (sp.P ^ a₀))ˣ × Fin T × Fin n × (ZMod (sp.P ^ n))ˣ × (ZMod (sp.P ^ 1))ˣ
  have : Nonempty Ω := ⟨(1, ⟨0, hT⟩, ⟨0, hn⟩, 1, 1)⟩
  let rotOf : Ω → ℂ := fun ω =>
    R1.rot ω.2.2.2.2 * sp.theta ^ (ω.2.2.1.val + 1 + ω.2.1.val) * Rn.rot ω.2.2.2.1 * RPhi.rot ω.1
  have hrot_unit : ∀ ω : Ω, ‖rotOf ω‖ = 1 := fun ω => by
    simp only [rotOf, norm_mul, norm_pow, R1.norm_rot, sp.norm_theta, Rn.norm_rot, RPhi.norm_rot,
      one_pow, one_mul]
  have hrot_J_int : ∀ ω : Ω, ∃ g : GaussianInt, ((J : ℕ) : ℂ) * rotOf ω = gaussToC g := by
    intro ⟨φ, t, s, μ, ν⟩
    let k := s.val + 1 + t.val
    have hk_le : k ≤ n + T := by have := s.isLt; have := t.isLt; omega
    let g : GaussianInt :=
      R1.num ν * Rn.num μ * RPhi.num φ * ((sp.P ^ (n + T - k) : ℕ) : GaussianInt) *
        (star sp.pi) ^ (2 * k)
    refine ⟨g, ?_⟩
    have hP0C : ((sp.P : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr sp.hP.ne_zero
    have hD1 : ((R1.Den : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := R1.hDen_pos; omega)
    have hDn : ((Rn.Den : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := Rn.hDen_pos; omega)
    have hD0 : ((RPhi.Den : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := RPhi.hDen_pos; omega)
    have hpow_split : ((sp.P ^ (n + T) : ℕ) : ℂ) =
        ((sp.P ^ (n + T - k) : ℕ) : ℂ) * ((sp.P : ℕ) : ℂ) ^ k := by
      have : sp.P ^ (n + T) = sp.P ^ (n + T - k) * sp.P ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk_le]
      rw [this]; push_cast; rfl
    simp only [rotOf, J, g, SplitPrime.UnitReps.rot, map_mul, map_pow, map_natCast, Nat.cast_mul]
    rw [show s.val + 1 + t.val = k from rfl, sp.theta_pow_eq k, hpow_split]
    field_simp [hP0C, hD1, hDn, hD0]
    simp only [map_pow, Nat.cast_pow]
    ring
  have hrot_periodic : ∀ (ω : Ω) (δ : ℝ) (z : ℂ) (g₀ : GaussianInt),
      Hits δ (rotOf ω) (z - ((J : ℕ) : ℂ) * gaussToC g₀) ↔ Hits δ (rotOf ω) z := by
    intro ω δ z g₀
    obtain ⟨g, hg⟩ := hrot_J_int ω
    have hmul : rotOf ω * (z - ((J : ℕ) : ℂ) * gaussToC g₀) = rotOf ω * z - gaussToC (g * g₀) := by
      calc rotOf ω * (z - ((J : ℕ) : ℂ) * gaussToC g₀)
          = rotOf ω * z - (((J : ℕ) : ℂ) * rotOf ω) * gaussToC g₀ := by ring
        _ = rotOf ω * z - gaussToC g * gaussToC g₀ := by rw [hg]
        _ = rotOf ω * z - gaussToC (g * g₀) := by rw [map_mul]
    simp only [Hits, hmul, Complex.sub_re, gaussToC_re, distInt_sub_int]
  let Unapprox : ℂ → Prop := fun z =>
    ∀ (a : GaussianInt) (b : ℕ),
      1 ≤ b → b ≤ H₀ → sp.pi ^ T ∣ a → (H₀ : ℝ) < ‖z - gaussToC a / (b : ℂ)‖
  have hpiT_dvd_J : sp.pi ^ T ∣ (J : GaussianInt) := by
    have h1 : sp.pi ^ T ∣ ((sp.P ^ T : ℕ) : GaussianInt) := by
      refine ⟨(star sp.pi) ^ T, ?_⟩
      rw [← mul_pow, sp.pi_mul_star, Nat.cast_pow]
    have h2 : ((sp.P ^ T : ℕ) : GaussianInt) ∣ (J : GaussianInt) := by
      have hd : sp.P ^ T ∣ J := dvd_mul_of_dvd_right (pow_dvd_pow sp.P (Nat.le_add_left T n)) _
      obtain ⟨q, hq⟩ := hd
      exact ⟨(q : GaussianInt), by rw [hq, Nat.cast_mul]⟩
    exact dvd_trans h1 h2
  have hunapprox_shift : ∀ (z : ℂ) (g₀ : GaussianInt),
      Unapprox z → Unapprox (z - ((J : ℕ) : ℂ) * gaussToC g₀) := by
    intro z g₀ hz a b hb1 hb2 hγa
    have hγ' : sp.pi ^ T ∣ (a + (b : GaussianInt) * (J : GaussianInt) * g₀) :=
      dvd_add hγa (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpiT_dvd_J _) _)
    have hb0C : ((b : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq : (z - ((J : ℕ) : ℂ) * gaussToC g₀) - gaussToC a / ((b : ℕ) : ℂ) =
        z - gaussToC (a + (b : GaussianInt) * (J : GaussianInt) * g₀) / ((b : ℕ) : ℂ) := by
      simp only [map_add, map_mul, map_natCast]
      field_simp [hb0C]
      ring
    rw [heq]
    exact hz _ b hb1 hb2 hγ'
  let inCell : Fin M_net × Fin M_net → ℂ → Prop := fun c z =>
    0 ≤ z.re ∧ z.re < (J : ℝ) ∧ 0 ≤ z.im ∧ z.im < (J : ℝ) ∧
    Nat.floor (z.re * (M_net : ℝ) / (J : ℝ)) = c.1.val ∧
    Nat.floor (z.im * (M_net : ℝ) / (J : ℝ)) = c.2.val
  let Tests : Finset (Fin M_net × Fin M_net) :=
    Finset.univ.filter fun c => ∃ z : ℂ, Unapprox z ∧ inCell c z
  let rep : Fin M_net × Fin M_net → ℂ := fun c =>
    if h : ∃ z : ℂ, Unapprox z ∧ inCell c z then h.choose else 0
  have hrep_spec : ∀ c ∈ Tests, Unapprox (rep c) ∧ inCell c (rep c) := by
    intro c hc
    have hex : ∃ z : ℂ, Unapprox z ∧ inCell c z := (Finset.mem_filter.mp hc).2
    simpa only [rep, hex, ↓reduceDIte] using hex.choose_spec
  let p : ℝ := ε / (384 * (n : ℝ) * (T : ℝ))
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    rw [div_le_one (by positivity)]
    nlinarith
  have hprob : ∀ c ∈ Tests, p * (Fintype.card Ω : ℝ) ≤
      ((Finset.univ.filter fun ω : Ω => Hits (ε / 4) (rotOf ω) (rep c)).card : ℝ) := by
    intro c hc
    exact lem_spacing_hit_prob sp hε0 hε1 hP_large R1 hn Rn h_heavy_small h_err_small
      ha₀ RPhi hPhi_large hT (hrep_spec c hc).1
  obtain ⟨S, hScard, hShits⟩ :=
    exists_hitting_finset_log Tests (fun ω c => Hits (ε / 4) (rotOf ω) (rep c)) hp0 hp1 hprob
  refine ⟨S.image rotOf, ?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨ω, _, rfl⟩
    exact hrot_unit ω
  · have hTcard : Tests.card ≤ M_net ^ 2 := by
      calc Tests.card ≤ Fintype.card (Fin M_net × Fin M_net) := Finset.card_le_univ _
        _ = M_net ^ 2 := by simp [sq]
    have hlog_le : Real.log ((Tests.card : ℝ) + 1) ≤ Real.log (((M_net ^ 2 : ℕ) : ℝ) + 1) := by
      apply Real.log_le_log (by positivity)
      have : (Tests.card : ℝ) ≤ ((M_net ^ 2 : ℕ) : ℝ) := by exact_mod_cast hTcard
      linarith only [this]
    have hceil_le : Nat.ceil ((Real.log ((Tests.card : ℝ) + 1) + 1) / p) ≤
        Nat.ceil ((Real.log (((M_net ^ 2 : ℕ) : ℝ)) + 1 + 1) / p) := by
      apply Nat.ceil_mono
      apply div_le_div_of_nonneg_right _ hp0.le
      have hlog_add : Real.log (((M_net ^ 2 : ℕ) : ℝ) + 1) ≤ Real.log ((M_net ^ 2 : ℕ) : ℝ) + 1 := by
        have hM2_ge1 : (1 : ℝ) ≤ ((M_net ^ 2 : ℕ) : ℝ) := by
          have : 1 ≤ M_net ^ 2 := pow_pos hMnet_pos 2
          exact_mod_cast this
        have hle2 : ((M_net ^ 2 : ℕ) : ℝ) + 1 ≤ ((M_net ^ 2 : ℕ) : ℝ) * Real.exp 1 := by
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          nlinarith
        calc Real.log (((M_net ^ 2 : ℕ) : ℝ) + 1)
            ≤ Real.log (((M_net ^ 2 : ℕ) : ℝ) * Real.exp 1) := Real.log_le_log (by positivity) hle2
          _ = Real.log ((M_net ^ 2 : ℕ) : ℝ) + 1 := by
              rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
      linarith only [hlog_le, hlog_add]
    exact (Finset.card_image_le.trans hScard).trans hceil_le
  · intro z hmiss
    by_contra hno
    push Not at hno
    have hz_unapprox : Unapprox z := fun a b hb1 hb2 hγa => hno a b hb1 hb2 hγa
    let kr : ℤ := Int.floor (z.re / (J : ℝ))
    let ki : ℤ := Int.floor (z.im / (J : ℝ))
    let g₀ : GaussianInt := ⟨kr, ki⟩
    let z' : ℂ := z - ((J : ℕ) : ℂ) * gaussToC g₀
    have hz'_re : z'.re = z.re - (J : ℝ) * (kr : ℝ) := by
      simp [z', g₀, Complex.mul_re]
    have hz'_im : z'.im = z.im - (J : ℝ) * (ki : ℝ) := by
      simp [z', g₀, Complex.mul_im]
    have hre0 : 0 ≤ z'.re := by
      rw [hz'_re]
      have h := Int.floor_le (z.re / (J : ℝ))
      have := (le_div_iff₀ hJ_posR).mp h
      linarith
    have hreJ : z'.re < (J : ℝ) := by
      rw [hz'_re]
      have h := Int.lt_floor_add_one (z.re / (J : ℝ))
      have := (div_lt_iff₀ hJ_posR).mp h
      linarith
    have him0 : 0 ≤ z'.im := by
      rw [hz'_im]
      have h := Int.floor_le (z.im / (J : ℝ))
      have := (le_div_iff₀ hJ_posR).mp h
      linarith
    have himJ : z'.im < (J : ℝ) := by
      rw [hz'_im]
      have h := Int.lt_floor_add_one (z.im / (J : ℝ))
      have := (div_lt_iff₀ hJ_posR).mp h
      linarith
    have hi_lt : Nat.floor (z'.re * (M_net : ℝ) / (J : ℝ)) < M_net := by
      rw [Nat.floor_lt (by positivity)]
      rw [div_lt_iff₀ hJ_posR]
      nlinarith
    have hj_lt : Nat.floor (z'.im * (M_net : ℝ) / (J : ℝ)) < M_net := by
      rw [Nat.floor_lt (by positivity)]
      rw [div_lt_iff₀ hJ_posR]
      nlinarith
    let c : Fin M_net × Fin M_net :=
      (⟨Nat.floor (z'.re * (M_net : ℝ) / (J : ℝ)), hi_lt⟩,
       ⟨Nat.floor (z'.im * (M_net : ℝ) / (J : ℝ)), hj_lt⟩)
    have hz'_cell : inCell c z' := ⟨hre0, hreJ, him0, himJ, rfl, rfl⟩
    have hc_mem : c ∈ Tests :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z', hunapprox_shift z g₀ hz_unapprox, hz'_cell⟩⟩
    obtain ⟨ω, hωS, hωhit⟩ := hShits c hc_mem
    have hrep_cell := (hrep_spec c hc_mem).2
    have hclose_1D : ∀ x₁ x₂ : ℝ, 0 ≤ x₁ → 0 ≤ x₂ →
        Nat.floor (x₁ * (M_net : ℝ) / (J : ℝ)) = Nat.floor (x₂ * (M_net : ℝ) / (J : ℝ)) →
        |x₁ - x₂| ≤ ε / 4 := by
      intro x₁ x₂ hx₁ hx₂ heq
      set k := Nat.floor (x₁ * (M_net : ℝ) / (J : ℝ))
      have h1a : (k : ℝ) ≤ x₁ * (M_net : ℝ) / (J : ℝ) := Nat.floor_le (by positivity)
      have h1b : x₁ * (M_net : ℝ) / (J : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2a : (k : ℝ) ≤ x₂ * (M_net : ℝ) / (J : ℝ) := by rw [heq]; exact Nat.floor_le (by positivity)
      have h2b : x₂ * (M_net : ℝ) / (J : ℝ) < (k : ℝ) + 1 := by rw [heq]; exact Nat.lt_floor_add_one _
      have habs : |(x₁ - x₂) * (M_net : ℝ) / (J : ℝ)| ≤ 1 := by
        rw [abs_le]
        have : (x₁ - x₂) * (M_net : ℝ) / (J : ℝ) =
            x₁ * (M_net : ℝ) / (J : ℝ) - x₂ * (M_net : ℝ) / (J : ℝ) := by ring
        rw [this]; constructor <;> linarith
      have hdiv : |x₁ - x₂| * ((M_net : ℝ) / (J : ℝ)) ≤ 1 := by
        have h1 : |(x₁ - x₂) * (M_net : ℝ) / (J : ℝ)| = |x₁ - x₂| * ((M_net : ℝ) / (J : ℝ)) := by
          rw [mul_div_assoc, abs_mul, abs_of_pos (div_pos hMnet_posR hJ_posR)]
        rwa [h1] at habs
      have hJM : (J : ℝ) / (M_net : ℝ) ≤ ε / 4 := by
        rw [div_le_div_iff₀ hMnet_posR (by norm_num : (0 : ℝ) < 4)]
        have := (div_le_iff₀ hε0).mp hMnet_ge
        linarith
      have hle : |x₁ - x₂| ≤ (J : ℝ) / (M_net : ℝ) := by
        rw [le_div_iff₀ hMnet_posR]
        have := mul_le_mul_of_nonneg_right hdiv hJ_posR.le
        have hcancel : |x₁ - x₂| * ((M_net : ℝ) / (J : ℝ)) * (J : ℝ) = |x₁ - x₂| * (M_net : ℝ) := by
          field_simp [hJ_posR.ne']
        linarith
      exact hle.trans hJM
    have hclose : ‖z' - rep c‖ ≤ ε / 2 := by
      have hre := hclose_1D z'.re (rep c).re hre0 hrep_cell.1 (by rw [hz'_cell.2.2.2.2.1, hrep_cell.2.2.2.2.1])
      have him := hclose_1D z'.im (rep c).im him0 hrep_cell.2.2.1 (by rw [hz'_cell.2.2.2.2.2, hrep_cell.2.2.2.2.2])
      have hsq_le : ∀ d : ℝ, |d| ≤ ε / 4 → d ^ 2 ≤ (ε / 4) ^ 2 := fun d hd => by
        rw [← sq_abs d]
        exact pow_le_pow_left₀ (abs_nonneg d) hd 2
      have hr2 : (z' - rep c).re ^ 2 ≤ (ε / 4) ^ 2 := by
        rw [Complex.sub_re]; exact hsq_le _ hre
      have hi2 : (z' - rep c).im ^ 2 ≤ (ε / 4) ^ 2 := by
        rw [Complex.sub_im]; exact hsq_le _ him
      have hsum_sq : (ε / 4) ^ 2 + (ε / 4) ^ 2 ≤ (ε / 2) ^ 2 := by nlinarith only [hε0]
      have hsq : ‖z' - rep c‖ ^ 2 ≤ (ε / 2) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        linarith only [hr2, hi2, hsum_sq]
      nlinarith only [hsq, norm_nonneg (z' - rep c), hε0]
    have hhit_z' : Hits ε (rotOf ω) z' := by
      have h1 := hits_of_close hωhit hclose
      refine ⟨h1.1, h1.2.trans (by linarith only [hε0])⟩
    have hhit_z : Hits ε (rotOf ω) z := (hrot_periodic ω ε z g₀).mp hhit_z'
    exact hmiss (rotOf ω) (Finset.mem_image_of_mem rotOf hωS) hhit_z

/-- Korsky Lemma 3.1 (`lem:spacing`): for small `ε`, there is `H₀ ≥ 2` with `log H₀ ≤ L ^ 32`
such that for any `R ≥ 2`, there exist `γ ∈ ℤ[i]` with `R < ‖gaussToC γ‖` and a set `U` of
unit complex numbers of size at most `(1 / ε) * (L + log R + 2) ^ 38` covering all points lacking
a `γ`-divisible approximation at scale `H₀`. -/
private lemma lem_spacing (hP4 : PrimeMod4Hyp) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ b₀ ≤ 1 / 4 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ b₀ →
        ∃ H₀ : ℕ, 2 ≤ H₀ ∧ Real.log (H₀ : ℝ) ≤ (Real.log (1 / ε)) ^ 32 ∧
          ∀ R : ℝ, 2 ≤ R →
            ∃ (γ : GaussianInt) (U : Finset ℂ),
              R < ‖gaussToC γ‖ ∧
              (∀ u ∈ U, ‖u‖ = 1) ∧
              (U.card : ℝ) ≤ (1 / ε) * (Real.log (1 / ε) + Real.log R + 2) ^ 38 ∧
              ∀ z : ℂ, (∀ u ∈ U, ¬ Hits ε u z) →
                ∃ (a : GaussianInt) (b : ℕ),
                  1 ≤ b ∧ b ≤ H₀ ∧ γ ∣ a ∧
                  ‖z - gaussToC a / (b : ℂ)‖ ≤ (H₀ : ℝ) := by
  obtain ⟨X₀, hX₀_100, hP4_fn⟩ := hP4
  have hX₀_pos : (0 : ℝ) < (X₀ : ℝ) := by exact_mod_cast (show 0 < X₀ by omega)
  let b₀ : ℝ := min (min (1 / 10000) (Real.exp (-1000))) (1 / (X₀ : ℝ))
  have hb₀_pos : 0 < b₀ := lt_min (lt_min (by norm_num) (Real.exp_pos _)) (by positivity)
  have hb₀_le4 : b₀ ≤ 1 / 4 := (min_le_left _ _).trans ((min_le_left _ _).trans (by norm_num))
  refine ⟨b₀, hb₀_pos, hb₀_le4, fun ε hε0 hεb => ?_⟩
  have hε_10000 : ε ≤ 1 / 10000 := hεb.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_4 : ε ≤ 1 / 4 := hε_10000.trans (by norm_num)
  have hε_exp : ε ≤ Real.exp (-1000) := hεb.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε_X0 : ε ≤ 1 / (X₀ : ℝ) := hεb.trans (min_le_right _ _)
  let L : ℝ := Real.log (1 / ε)
  have hinv_ge_exp : Real.exp 1000 ≤ 1 / ε := by
    rw [le_div_iff₀ hε0]
    have h1 := mul_le_mul_of_nonneg_left hε_exp (Real.exp_pos 1000).le
    rw [← Real.exp_add] at h1
    simpa using h1
  have hL_ge : (1000 : ℝ) ≤ L := by
    calc (1000 : ℝ) = Real.log (Real.exp 1000) := (Real.log_exp 1000).symm
      _ ≤ Real.log (1 / ε) := Real.log_le_log (Real.exp_pos _) hinv_ge_exp
  have hL_pos : 0 < L := by linarith
  have hinv_ge_X0 : (X₀ : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε0]
    have := (le_div_iff₀ hX₀_pos).mp hε_X0
    linarith
  have hinv_ge_100 : (100 : ℝ) ≤ 1 / ε :=
    (show (100 : ℝ) ≤ (X₀ : ℝ) by exact_mod_cast hX₀_100).trans hinv_ge_X0
  let X : ℕ := Nat.ceil ((1 / ε) ^ 32)
  have hX_ge_real : (1 / ε) ^ 32 ≤ (X : ℝ) := Nat.le_ceil _
  have hX_ge_X0 : X₀ ≤ X := by
    have h1 : (X₀ : ℝ) ≤ (1 / ε) ^ 32 := by
      have hpow : (1 / ε) ^ 1 ≤ (1 / ε) ^ 32 :=
        pow_le_pow_right₀ (by linarith) (by omega)
      rw [pow_one] at hpow
      exact hinv_ge_X0.trans hpow
    exact_mod_cast h1.trans hX_ge_real
  have hX_le : (X : ℝ) ≤ 2 * (1 / ε) ^ 32 := by
    have hlt : (X : ℝ) < (1 / ε) ^ 32 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hge1 : (1 : ℝ) ≤ (1 / ε) ^ 32 := one_le_pow₀ (by linarith)
    linarith
  obtain ⟨P, hP_prime, hP_mod4, hXP, hPX2⟩ := hP4_fn X hX_ge_X0
  obtain ⟨sp, hspP⟩ : ∃ sp : SplitPrime, sp.P = P := ⟨SplitPrime.ofPrime hP_prime hP_mod4, rfl⟩
  have hP_posR : (0 : ℝ) < (sp.P : ℝ) := by exact_mod_cast sp.hP.pos
  have hP_ge1R : (1 : ℝ) ≤ (sp.P : ℝ) := by exact_mod_cast sp.hP.one_le
  have hlogP_nn : 0 ≤ Real.log (sp.P : ℝ) := Real.log_nonneg hP_ge1R
  have hP_ge : (1 / ε) ^ 32 ≤ (sp.P : ℝ) := by
    rw [hspP]; exact hX_ge_real.trans (by exact_mod_cast hXP)
  have hP_le : (sp.P : ℝ) ≤ (1 / ε) ^ 65 := by
    have h1 : (sp.P : ℝ) ≤ (X : ℝ) ^ 2 := by rw [hspP]; exact_mod_cast hPX2
    have h2 : (X : ℝ) ^ 2 ≤ (2 * (1 / ε) ^ 32) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg X) hX_le 2
    have h2' : (2 * (1 / ε) ^ 32) ^ 2 = 4 * (1 / ε) ^ 64 := by ring
    have h3 : 4 * (1 / ε) ^ 64 ≤ (1 / ε) ^ 65 := by
      rw [show (1 / ε) ^ 65 = (1 / ε) * (1 / ε) ^ 64 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hinv_ge_100]) (by positivity)
    linarith only [h1, h2, h2', h3]
  have hlogP_ge : 32 * L ≤ Real.log (sp.P : ℝ) := by
    have h := Real.log_le_log (by positivity) hP_ge
    rw [Real.log_pow] at h; simpa only [Nat.cast_ofNat] using h
  have hlogP_le : Real.log (sp.P : ℝ) ≤ 65 * L := by
    have h := Real.log_le_log hP_posR hP_le
    rw [Real.log_pow] at h; simpa only [Nat.cast_ofNat] using h
  have hP_large : 1 / (sp.P : ℝ) ≤ ε / 64 := by
    have h1 : 1 / (sp.P : ℝ) ≤ ε ^ 32 := by
      rw [div_le_iff₀ hP_posR]
      have hmul := mul_le_mul_of_nonneg_left hP_ge (by positivity : (0 : ℝ) ≤ ε ^ 32)
      have hcancel : ε ^ 32 * (1 / ε) ^ 32 = 1 := by
        rw [← mul_pow, mul_one_div_cancel hε0.ne', one_pow]
      linarith only [hmul, hcancel]
    have h2 : ε ^ 32 ≤ ε / 64 := by
      have h31 : ε ^ 31 ≤ 1 / 64 := by
        calc ε ^ 31 ≤ (1 / 4 : ℝ) ^ 31 := pow_le_pow_left₀ hε0.le hε_4 31
          _ ≤ 1 / 64 := by norm_num
      have := mul_le_mul_of_nonneg_left h31 hε0.le
      rw [show ε * ε ^ 31 = ε ^ 32 by ring] at this
      linarith only [this]
    exact h1.trans h2
  have hP_m18 : (sp.P : ℝ) ^ (-(1 : ℝ) / 8) ≤ ε ^ 4 := by
    have hpow8 : ((1 / ε) ^ 4) ^ (8 : ℝ) ≤ (sp.P : ℝ) := by
      rw [show ((1 / ε) ^ 4) ^ (8 : ℝ) = (1 / ε) ^ 32 by
        rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]]
      exact hP_ge
    have h1 : (1 / ε) ^ 4 ≤ (sp.P : ℝ) ^ ((1 : ℝ) / 8) := by
      have h := Real.rpow_le_rpow (by positivity) hpow8 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_mul (by positivity)] at h
      simpa using h
    have h2 : (sp.P : ℝ) ^ (-(1 : ℝ) / 8) = ((sp.P : ℝ) ^ ((1 : ℝ) / 8))⁻¹ := by
      rw [show (-(1 : ℝ) / 8) = -((1 : ℝ) / 8) by ring, Real.rpow_neg hP_posR.le]
    rw [h2]
    have h3 : ((sp.P : ℝ) ^ ((1 : ℝ) / 8))⁻¹ ≤ ((1 / ε) ^ 4)⁻¹ :=
      inv_anti₀ (by positivity) h1
    simpa [inv_pow] using h3
  obtain ⟨R1⟩ : Nonempty (sp.UnitReps 1 le_rfl) := ⟨sp.buildUnitReps 1 le_rfl⟩
  have hlogB_le : Real.log (R1.Den : ℝ) ≤ L ^ 4 := by
    have h1 : Real.log (R1.Den : ℝ) ≤ 8 * ((1 : ℝ) * Real.log (sp.P : ℝ) + 1) ^ 2 := by
      simpa using R1.hDen_log
    have h2 : (1 : ℝ) * Real.log (sp.P : ℝ) + 1 ≤ 66 * L := by linarith only [hlogP_le, hL_ge]
    have h3 : 8 * ((1 : ℝ) * Real.log (sp.P : ℝ) + 1) ^ 2 ≤ 8 * (66 * L) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by linarith only [hlogP_nn]) h2 2
      linarith only [hsq]
    have h4 : 8 * (66 * L) ^ 2 ≤ L ^ 4 := by
      have hL2 : (1000000 : ℝ) ≤ L ^ 2 := by nlinarith only [hL_ge]
      have hL2_nn : (0 : ℝ) ≤ L ^ 2 := sq_nonneg L
      have hmul := mul_le_mul_of_nonneg_right hL2 hL2_nn
      linarith only [hmul, hL2_nn, show L ^ 2 * L ^ 2 = L ^ 4 by ring,
        show 8 * (66 * L) ^ 2 = 34848 * L ^ 2 by ring]
    linarith only [h1, h3, h4]
  let m : ℕ := Nat.ceil (10000 * L)
  have hm_ge : 10000 * L ≤ (m : ℝ) := Nat.le_ceil _
  have hm_pos : 1 ≤ m := by
    have : (1 : ℝ) ≤ (m : ℝ) := by linarith only [hm_ge, hL_ge]
    exact_mod_cast this
  have hm_le : (m : ℝ) ≤ 10001 * L := by
    have hlt : (m : ℝ) < 10000 * L + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hlt, hL_ge]
  let n : ℕ := 2 * m
  have hn : 1 ≤ n := by omega
  have hn_le : (n : ℝ) ≤ L ^ 3 := by
    have h1 : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast rfl
    have hL2 : (1000000 : ℝ) ≤ L ^ 2 := by nlinarith only [hL_ge]
    have hmul := mul_le_mul_of_nonneg_left hL2 hL_pos.le
    linarith only [h1, hm_le, hmul, show L * L ^ 2 = L ^ 3 by ring]
  obtain ⟨Rn⟩ : Nonempty (sp.UnitReps n hn) := ⟨sp.buildUnitReps n hn⟩
  have hlogD_le : Real.log (Rn.Den : ℝ) ≤ L ^ 13 := by
    have h1 := Rn.hDen_log
    have hlogP_L2 : Real.log (sp.P : ℝ) ≤ L ^ 2 := by nlinarith only [hlogP_le, hL_ge]
    have hprod : (n : ℝ) * Real.log (sp.P : ℝ) + 1 ≤ L ^ 6 := by
      have hmul : (n : ℝ) * Real.log (sp.P : ℝ) ≤ L ^ 3 * L ^ 2 :=
        mul_le_mul hn_le hlogP_L2 hlogP_nn (by positivity)
      have hL5 : L ^ 3 * L ^ 2 + 1 ≤ L ^ 6 := by
        have h1000 : (1000 : ℝ) * L ^ 5 ≤ L ^ 6 := by
          rw [show L ^ 6 = L * L ^ 5 by ring]
          exact mul_le_mul_of_nonneg_right hL_ge (by positivity)
        have hL5_1 : (1 : ℝ) ≤ L ^ 5 := one_le_pow₀ (by linarith only [hL_ge])
        linarith only [h1000, hL5_1, show L ^ 3 * L ^ 2 = L ^ 5 by ring]
      linarith only [hmul, hL5]
    have hsq : 8 * ((n : ℝ) * Real.log (sp.P : ℝ) + 1) ^ 2 ≤ 8 * (L ^ 6) ^ 2 := by
      have hnn : 0 ≤ (n : ℝ) * Real.log (sp.P : ℝ) + 1 := by
        have := mul_nonneg (Nat.cast_nonneg n) hlogP_nn
        linarith only [this]
      have hpow := pow_le_pow_left₀ hnn hprod 2
      linarith only [hpow]
    have h8 : 8 * (L ^ 6) ^ 2 ≤ L ^ 13 := by
      rw [show (L ^ 6) ^ 2 = L ^ 12 by ring, show L ^ 13 = L * L ^ 12 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hL_ge]) (by positivity)
    linarith only [h1, hsq, h8]
  have h_card_units_ge : ∀ (k : ℕ) (hk : 1 ≤ k),
      letI : NeZero (sp.P ^ k) := sp.neZero_P_pow k
      (1 / 2 : ℝ) * (sp.P : ℝ) ^ k ≤ (Fintype.card (ZMod (sp.P ^ k))ˣ : ℝ) := by
    intro k hk
    have : NeZero (sp.P ^ k) := sp.neZero_P_pow k
    have hcard : Fintype.card (ZMod (sp.P ^ k))ˣ = sp.P ^ (k - 1) * (sp.P - 1) := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow sp.hP hk]
    rw [hcard]
    have h2 : sp.P ^ k ≤ 2 * (sp.P ^ (k - 1) * (sp.P - 1)) := by
      have hP2 : 2 ≤ sp.P := sp.hP.two_le
      have hpow : sp.P ^ k = sp.P ^ (k - 1) * sp.P := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      rw [hpow]
      have : sp.P ≤ 2 * (sp.P - 1) := by omega
      calc sp.P ^ (k - 1) * sp.P ≤ sp.P ^ (k - 1) * (2 * (sp.P - 1)) := Nat.mul_le_mul_left _ this
        _ = 2 * (sp.P ^ (k - 1) * (sp.P - 1)) := by ring
    have h2R : (sp.P : ℝ) ^ k ≤ 2 * ((sp.P ^ (k - 1) * (sp.P - 1) : ℕ) : ℝ) := by
      exact_mod_cast h2
    linarith only [h2R]
  have h_heavy_small :
      letI : NeZero (sp.P ^ n) := sp.neZero_P_pow n
      25 * ((R1.Den : ℝ) ^ 2 * ((Nat.ceil (32 / ε) : ℕ) : ℝ) ^ 2) ^ 2 *
          ((sp.P : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 * n) ≤
        (1 / 3 : ℝ) * ((Fintype.card (ZMod (sp.P ^ n))ˣ : ℕ) : ℝ) := by
    have : NeZero (sp.P ^ n) := sp.neZero_P_pow n
    have hrpow : ((sp.P : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 * n) = (sp.P : ℝ) ^ m := by
      rw [show 2 * n = 4 * m by omega, pow_mul]
      have h4 : ((sp.P : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (sp.P : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hP_posR.le]
        norm_num
      rw [h4]
    rw [hrpow]
    have hMg_le : ((Nat.ceil (32 / ε) : ℕ) : ℝ) ≤ 33 / ε := by
      have hlt : ((Nat.ceil (32 / ε) : ℕ) : ℝ) < 32 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1 : (1 : ℝ) ≤ 1 / ε := by linarith only [hinv_ge_100]
      linarith only [hlt, h1, show 32 / ε + 1 / ε = 33 / ε by ring]
    have hlogMg : Real.log ((Nat.ceil (32 / ε) : ℕ) : ℝ) ≤ 2 * L := by
      have hMg_pos : (0 : ℝ) < ((Nat.ceil (32 / ε) : ℕ) : ℝ) := by
        exact_mod_cast Nat.ceil_pos.mpr (by positivity : (0 : ℝ) < 32 / ε)
      have h1 : Real.log ((Nat.ceil (32 / ε) : ℕ) : ℝ) ≤ Real.log (33 * (1 / ε)) :=
        Real.log_le_log hMg_pos (by simpa [div_eq_mul_inv] using hMg_le)
      rw [Real.log_mul (by norm_num) (by positivity)] at h1
      have h33 : Real.log 33 ≤ 33 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 33)]
      linarith only [h1, h33, hL_ge]
    have hlog150 : Real.log (150 : ℝ) ≤ 150 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 150)]
    have hB_posR : (0 : ℝ) < (R1.Den : ℝ) := by exact_mod_cast R1.hDen_pos
    have hMg_posR : (0 : ℝ) < ((Nat.ceil (32 / ε) : ℕ) : ℝ) := by
      exact_mod_cast Nat.ceil_pos.mpr (by positivity : (0 : ℝ) < 32 / ε)
    have hlog_lhs :
        Real.log (150 * ((R1.Den : ℝ) ^ 2 * ((Nat.ceil (32 / ε) : ℕ) : ℝ) ^ 2) ^ 2) ≤
          (m : ℝ) * Real.log (sp.P : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      simp only [Nat.cast_ofNat]
      have hlogB_2 : Real.log (R1.Den : ℝ) ≤ 40000 * L ^ 2 := by
        have h1 : Real.log (R1.Den : ℝ) ≤ 8 * ((1 : ℝ) * Real.log (sp.P : ℝ) + 1) ^ 2 := by
          simpa using R1.hDen_log
        have h2 : (1 : ℝ) * Real.log (sp.P : ℝ) + 1 ≤ 66 * L := by linarith only [hlogP_le, hL_ge]
        have hsq := pow_le_pow_left₀ (by linarith only [hlogP_nn]) h2 2
        linarith only [h1, hsq, show 8 * (66 * L) ^ 2 = 34848 * L ^ 2 by ring, sq_nonneg L]
      have hmP : 320000 * L ^ 2 ≤ (m : ℝ) * Real.log (sp.P : ℝ) := by
        calc 320000 * L ^ 2 = (10000 * L) * (32 * L) := by ring
          _ ≤ (m : ℝ) * Real.log (sp.P : ℝ) :=
            mul_le_mul hm_ge hlogP_ge (by positivity) (by positivity)
      have hL1 : L ≤ L ^ 2 := by nlinarith only [hL_ge]
      have h1L2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith only [hL_ge]
      linarith only [hlog150, hlogB_2, hlogMg, hL1, h1L2, hmP]
    have h150_le : 150 * ((R1.Den : ℝ) ^ 2 * ((Nat.ceil (32 / ε) : ℕ) : ℝ) ^ 2) ^ 2 ≤
        (sp.P : ℝ) ^ m := by
      have hexp := Real.exp_le_exp.mpr hlog_lhs
      rw [Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log hP_posR] at hexp
      exact hexp
    have hPm_sq : (sp.P : ℝ) ^ m * (sp.P : ℝ) ^ m = (sp.P : ℝ) ^ n := by
      rw [← pow_add]; congr 1; omega
    have hcard := h_card_units_ge n hn
    have hmul := mul_le_mul_of_nonneg_right h150_le (pow_nonneg hP_posR.le m)
    rw [hPm_sq] at hmul
    linarith only [hmul, hcard]
  have h_err_small : Real.sqrt 2 * (sp.P : ℝ) ^ (-(1 : ℝ) / 8) ≤ ε / (192 * (n : ℝ)) := by
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_iff]; norm_num
    have hL_le_inv : L ≤ 1 / ε := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / ε by positivity)]
    have hn_le_30k : (n : ℝ) ≤ 30000 * L := by
      have : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast rfl
      linarith only [this, hm_le, hL_ge]
    have h192 : 192 * (n : ℝ) * (2 * ε ^ 4) ≤ ε := by
      have h1 : (n : ℝ) * ε ≤ 30000 := by
        have hn_inv : (n : ℝ) ≤ 30000 * (1 / ε) := by linarith only [hn_le_30k, hL_le_inv]
        have h := mul_le_mul_of_nonneg_right hn_inv hε0.le
        rw [show 30000 * (1 / ε) * ε = 30000 by field_simp [hε0.ne']] at h
        exact h
      have h2 : 192 * 2 * 30000 * ε ^ 2 ≤ 1 := by
        have hsq := pow_le_pow_left₀ hε0.le hε_10000 2
        linarith only [hsq, show (1 / 10000 : ℝ) ^ 2 = 1 / 100000000 by norm_num]
      have h3 : 192 * (n : ℝ) * (2 * ε ^ 4) = (192 * 2 * ((n : ℝ) * ε) * ε ^ 2) * ε := by ring
      rw [h3]
      have h4 : 192 * 2 * ((n : ℝ) * ε) * ε ^ 2 ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 192 * 2 * ε ^ 2)
        linarith only [hmul, h2]
      have h5 := mul_le_mul_of_nonneg_right h4 hε0.le
      linarith only [h5]
    have hprod_le : Real.sqrt 2 * (sp.P : ℝ) ^ (-(1 : ℝ) / 8) ≤ 2 * ε ^ 4 :=
      mul_le_mul hsq2 hP_m18 (Real.rpow_nonneg hP_posR.le _) (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hprod_le (by positivity : (0 : ℝ) ≤ 192 * (n : ℝ))
    linarith only [hmul, h192]
  let a₀ : ℕ := Nat.ceil (L ^ 12)
  have ha₀_ge : L ^ 12 ≤ (a₀ : ℝ) := Nat.le_ceil _
  have ha₀ : 1 ≤ a₀ := by
    have h1 : (1 : ℝ) ≤ L ^ 12 := one_le_pow₀ (by linarith only [hL_ge])
    exact_mod_cast h1.trans ha₀_ge
  have ha₀_le : (a₀ : ℝ) ≤ 2 * L ^ 12 := by
    have hlt : (a₀ : ℝ) < L ^ 12 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ L ^ 12 := one_le_pow₀ (by linarith only [hL_ge])
    linarith only [hlt, h1]
  obtain ⟨RPhi⟩ : Nonempty (sp.UnitReps a₀ ha₀) := ⟨sp.buildUnitReps a₀ ha₀⟩
  have hPhi_large :
      letI : NeZero (sp.P ^ a₀) := sp.neZero_P_pow a₀
      8 * (R1.Den * Rn.Den) ^ 2 ≤ Fintype.card (ZMod (sp.P ^ a₀))ˣ := by
    have : NeZero (sp.P ^ a₀) := sp.neZero_P_pow a₀
    have hlog16 : Real.log (16 : ℝ) ≤ 16 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)]
    have hlog_lhs : Real.log (16 * ((R1.Den : ℝ) * (Rn.Den : ℝ)) ^ 2) ≤
        (a₀ : ℝ) * Real.log (sp.P : ℝ) := by
      have hBpos : (0 : ℝ) < (R1.Den : ℝ) := by exact_mod_cast R1.hDen_pos
      have hDpos : (0 : ℝ) < (Rn.Den : ℝ) := by exact_mod_cast Rn.hDen_pos
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        Real.log_mul hBpos.ne' hDpos.ne']
      simp only [Nat.cast_ofNat]
      have haP : 32 * L ^ 13 ≤ (a₀ : ℝ) * Real.log (sp.P : ℝ) := by
        calc 32 * L ^ 13 = L ^ 12 * (32 * L) := by ring
          _ ≤ (a₀ : ℝ) * Real.log (sp.P : ℝ) :=
            mul_le_mul ha₀_ge hlogP_ge (by positivity) (by positivity)
      have hL13 : (1 : ℝ) ≤ L ^ 13 := one_le_pow₀ (by linarith only [hL_ge])
      have hL4_13 : L ^ 4 ≤ L ^ 13 := pow_le_pow_right₀ (by linarith only [hL_ge]) (by omega)
      linarith only [hlog16, hlogB_le, hlogD_le, haP, hL13, hL4_13]
    have h16_le : 16 * ((R1.Den : ℝ) * (Rn.Den : ℝ)) ^ 2 ≤ (sp.P : ℝ) ^ a₀ := by
      have hexp := Real.exp_le_exp.mpr hlog_lhs
      have hpos : (0 : ℝ) < 16 * ((R1.Den : ℝ) * (Rn.Den : ℝ)) ^ 2 := by
        have : (0 : ℝ) < (R1.Den : ℝ) := by exact_mod_cast R1.hDen_pos
        have : (0 : ℝ) < (Rn.Den : ℝ) := by exact_mod_cast Rn.hDen_pos
        positivity
      rw [Real.exp_log hpos, Real.exp_nat_mul, Real.exp_log hP_posR] at hexp
      exact hexp
    have hcard := h_card_units_ge a₀ ha₀
    have hleR : ((8 * (R1.Den * Rn.Den) ^ 2 : ℕ) : ℝ) ≤ (Fintype.card (ZMod (sp.P ^ a₀))ˣ : ℝ) := by
      push_cast; linarith only [h16_le, hcard]
    exact_mod_cast hleR
  have hlogD0_le : Real.log (RPhi.Den : ℝ) ≤ L ^ 31 := by
    have h1 := RPhi.hDen_log
    have hlogP_L2 : Real.log (sp.P : ℝ) ≤ L ^ 2 := by nlinarith only [hlogP_le, hL_ge]
    have hprod : (a₀ : ℝ) * Real.log (sp.P : ℝ) + 1 ≤ L ^ 15 := by
      have hmul : (a₀ : ℝ) * Real.log (sp.P : ℝ) ≤ (2 * L ^ 12) * L ^ 2 :=
        mul_le_mul ha₀_le hlogP_L2 hlogP_nn (by positivity)
      have hL14 : (1000 : ℝ) * L ^ 14 ≤ L ^ 15 := by
        rw [show L ^ 15 = L * L ^ 14 by ring]
        exact mul_le_mul_of_nonneg_right hL_ge (by positivity)
      have h1_14 : (1 : ℝ) ≤ L ^ 14 := one_le_pow₀ (by linarith only [hL_ge])
      linarith only [hmul, hL14, h1_14, show (2 * L ^ 12) * L ^ 2 = 2 * L ^ 14 by ring]
    have hsq : 8 * ((a₀ : ℝ) * Real.log (sp.P : ℝ) + 1) ^ 2 ≤ 8 * (L ^ 15) ^ 2 := by
      have hnn : 0 ≤ (a₀ : ℝ) * Real.log (sp.P : ℝ) + 1 := by
        have := mul_nonneg (Nat.cast_nonneg a₀) hlogP_nn
        linarith only [this]
      have hpow := pow_le_pow_left₀ hnn hprod 2
      linarith only [hpow]
    have h8 : 8 * (L ^ 15) ^ 2 ≤ L ^ 31 := by
      rw [← pow_mul, show 15 * 2 = 30 by norm_num, pow_succ' L 30]
      exact mul_le_mul_of_nonneg_right (by linarith only [hL_ge]) (pow_nonneg hL_pos.le 30)
    linarith only [h1, hsq, h8]
  let H₀ : ℕ := 10 * RPhi.Den ^ 2
  have hH₀_ge2 : 2 ≤ H₀ := by have h := RPhi.hDen_pos; dsimp only [H₀]; nlinarith only [h]
  have hlogH₀ : Real.log (H₀ : ℝ) ≤ L ^ 32 := by
    have hD0_pos : (0 : ℝ) < (RPhi.Den : ℝ) := by exact_mod_cast RPhi.hDen_pos
    have h1 : Real.log (H₀ : ℝ) = Real.log 10 + 2 * Real.log (RPhi.Den : ℝ) := by
      simp only [H₀, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      simp only [Nat.cast_ofNat]
    have h10 : Real.log 10 ≤ 10 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
    have hL31_32 : (1000 : ℝ) * L ^ 31 ≤ L ^ 32 := by
      rw [pow_succ' L 31]
      exact mul_le_mul_of_nonneg_right hL_ge (pow_nonneg hL_pos.le 31)
    have h1_31 : (1 : ℝ) ≤ L ^ 31 := one_le_pow₀ (by linarith only [hL_ge])
    linarith only [h1, h10, hlogD0_le, hL31_32, h1_31]
  refine ⟨H₀, hH₀_ge2, hlogH₀, fun R hR => ?_⟩
  have hR_pos : 0 < R := by linarith only [hR]
  have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith only [hR])
  have hlogP_pos : 0 < Real.log (sp.P : ℝ) := by linarith only [hlogP_ge, hL_ge]
  let T : ℕ := Nat.ceil (2 * Real.log R / Real.log (sp.P : ℝ)) + 1
  have hT : 1 ≤ T := by omega
  have hT_gt : 2 * Real.log R / Real.log (sp.P : ℝ) < (T : ℝ) := by
    have hle : 2 * Real.log R / Real.log (sp.P : ℝ) ≤ (Nat.ceil (2 * Real.log R / Real.log (sp.P : ℝ)) : ℝ) :=
      Nat.le_ceil _
    have hTeq : (T : ℝ) = (Nat.ceil (2 * Real.log R / Real.log (sp.P : ℝ)) : ℝ) + 1 := by
      exact_mod_cast rfl
    linarith only [hle, hTeq]
  have hT_le : (T : ℝ) ≤ Real.log R + 2 := by
    have hlt : (Nat.ceil (2 * Real.log R / Real.log (sp.P : ℝ)) : ℝ) <
        2 * Real.log R / Real.log (sp.P : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hdiv_le : 2 * Real.log R / Real.log (sp.P : ℝ) ≤ Real.log R := by
      rw [div_le_iff₀ hlogP_pos]
      nlinarith only [hlogR_nn, hlogP_ge, hL_ge]
    have hTeq : (T : ℝ) = (Nat.ceil (2 * Real.log R / Real.log (sp.P : ℝ)) : ℝ) + 1 := by
      exact_mod_cast rfl
    linarith only [hlt, hdiv_le, hTeq]
  have hγ_gt : R < ‖gaussToC (sp.pi ^ T)‖ := by
    rw [map_pow, norm_pow, sp.norm_gaussToC_pi]
    have hlog_lt : Real.log R < Real.log ((Real.sqrt (sp.P : ℝ)) ^ T) := by
      rw [Real.log_pow, Real.log_sqrt hP_posR.le]
      have hmul := (div_lt_iff₀ hlogP_pos).mp hT_gt
      linarith only [hmul]
    have hexp := Real.exp_lt_exp.mpr hlog_lt
    rwa [Real.exp_log hR_pos, Real.exp_log (pow_pos (Real.sqrt_pos.mpr hP_posR) T)] at hexp
  obtain ⟨U, hU_unit, hU_card, hU_cov⟩ :=
    lem_spacing_core sp hε0 hε_4 hP_large R1 hn Rn h_heavy_small h_err_small
      ha₀ RPhi hPhi_large hT
  refine ⟨sp.pi ^ T, U, hγ_gt, hU_unit, ?_, hU_cov⟩
  let J : ℕ := R1.Den * Rn.Den * RPhi.Den * sp.P ^ (n + T)
  let M_net : ℕ := Nat.ceil (4 * (J : ℝ) / ε)
  obtain ⟨W, hW_eq⟩ : ∃ W : ℝ, W = L + Real.log R + 2 := ⟨_, rfl⟩
  have hW_ge : (1000 : ℝ) ≤ W := by linarith only [hW_eq, hL_ge, hlogR_nn]
  have hW_pos : 0 < W := by linarith only [hW_ge]
  have hL_le_W : L ≤ W := by linarith only [hW_eq, hlogR_nn]
  have hJ_pos : 1 ≤ J := by
    have := R1.hDen_pos; have := Rn.hDen_pos; have := RPhi.hDen_pos; have := sp.hP.pos
    dsimp only [J]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos R1.hDen_pos Rn.hDen_pos) RPhi.hDen_pos)
      (pow_pos sp.hP.pos _)
  have hJ_posR : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ_pos
  have hlogJ : Real.log (J : ℝ) ≤ W ^ 32 := by
    have hBpos : (0 : ℝ) < (R1.Den : ℝ) := by exact_mod_cast R1.hDen_pos
    have hDpos : (0 : ℝ) < (Rn.Den : ℝ) := by exact_mod_cast Rn.hDen_pos
    have hD0pos : (0 : ℝ) < (RPhi.Den : ℝ) := by exact_mod_cast RPhi.hDen_pos
    have hJ_eq : Real.log (J : ℝ) = Real.log (R1.Den : ℝ) + Real.log (Rn.Den : ℝ) +
        Real.log (RPhi.Den : ℝ) + ((n : ℝ) + (T : ℝ)) * Real.log (sp.P : ℝ) := by
      simp only [J, Nat.cast_mul, Nat.cast_pow]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_add]
    have hlogP_W2 : Real.log (sp.P : ℝ) ≤ W ^ 2 := by nlinarith only [hlogP_le, hL_le_W, hW_ge]
    have hnT_W3 : (n : ℝ) + (T : ℝ) ≤ 2 * W ^ 3 := by
      have h1 : (n : ℝ) ≤ W ^ 3 := hn_le.trans (pow_le_pow_left₀ hL_pos.le hL_le_W 3)
      have h2 : (T : ℝ) ≤ W := by linarith only [hT_le, hL_pos, hW_eq]
      have h3 : W ≤ W ^ 3 := by
        simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ W by linarith only [hW_ge]) (show 1 ≤ 3 by omega)
      linarith only [h1, h2, h3]
    have hprod : ((n : ℝ) + (T : ℝ)) * Real.log (sp.P : ℝ) ≤ 2 * W ^ 5 := by
      have := mul_le_mul hnT_W3 hlogP_W2 hlogP_nn (by positivity)
      linarith only [this, show 2 * W ^ 3 * W ^ 2 = 2 * W ^ 5 by ring]
    have hL4 : L ^ 4 ≤ W ^ 31 :=
      (pow_le_pow_left₀ hL_pos.le hL_le_W 4).trans (pow_le_pow_right₀ (by linarith only [hW_ge]) (by omega))
    have hL13 : L ^ 13 ≤ W ^ 31 :=
      (pow_le_pow_left₀ hL_pos.le hL_le_W 13).trans (pow_le_pow_right₀ (by linarith only [hW_ge]) (by omega))
    have hL31 : L ^ 31 ≤ W ^ 31 := pow_le_pow_left₀ hL_pos.le hL_le_W 31
    have hW5 : W ^ 5 ≤ W ^ 31 := pow_le_pow_right₀ (by linarith only [hW_ge]) (by omega)
    have hW31_nn : (0 : ℝ) ≤ W ^ 31 := pow_nonneg hW_pos.le 31
    have hW31_32 : (1000 : ℝ) * W ^ 31 ≤ W ^ 32 := by
      rw [pow_succ' W 31]
      exact mul_le_mul_of_nonneg_right hW_ge hW31_nn
    linarith only [hJ_eq, hlogB_le, hlogD_le, hlogD0_le, hprod, hL4, hL13, hL31, hW5, hW31_32, hW31_nn]
  have hMnet_le : (M_net : ℝ) ≤ 5 * (J : ℝ) / ε := by
    have hlt : (M_net : ℝ) < 4 * (J : ℝ) / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ (J : ℝ) / ε := by
      rw [one_le_div hε0]
      have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_pos
      linarith only [this, hε_4]
    linarith only [hlt, h1, show 4 * (J : ℝ) / ε + (J : ℝ) / ε = 5 * (J : ℝ) / ε by ring]
  have hMnet_pos : 0 < M_net := Nat.ceil_pos.mpr (by positivity : (0 : ℝ) < 4 * (J : ℝ) / ε)
  have hlogM2 : Real.log ((M_net ^ 2 : ℕ) : ℝ) + 1 + 1 ≤ 3 * W ^ 32 := by
    have hMpos : (0 : ℝ) < (M_net : ℝ) := Nat.cast_pos.mpr hMnet_pos
    have h1 : Real.log ((M_net ^ 2 : ℕ) : ℝ) = 2 * Real.log (M_net : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]; simp only [Nat.cast_ofNat]
    have h2 : Real.log (M_net : ℝ) ≤ Real.log (5 * (J : ℝ) * (1 / ε)) :=
      Real.log_le_log hMpos (by simpa [div_eq_mul_inv, mul_assoc] using hMnet_le)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hJ_posR.ne'] at h2
    have h2' : Real.log (M_net : ℝ) ≤ Real.log 5 + Real.log (J : ℝ) + L := h2
    have h5 : Real.log 5 ≤ 5 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]
    have hW2_32 : W ^ 2 ≤ W ^ 32 :=
      pow_le_pow_right₀ (show (1 : ℝ) ≤ W by linarith only [hW_ge]) (show 2 ≤ 32 by omega)
    have h1000W : 1000 * W ≤ W ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hW_ge hW_pos.le
    linarith only [h1, h2', h5, hlogJ, hL_le_W, hW_ge, hW2_32, h1000W]
  have hnum_nn : 0 ≤ Real.log ((M_net ^ 2 : ℕ) : ℝ) + 1 + 1 := by
    have hM1 : (1 : ℝ) ≤ ((M_net ^ 2 : ℕ) : ℝ) := Nat.one_le_cast.mpr (pow_pos hMnet_pos 2)
    linarith [Real.log_nonneg hM1]
  have hU_le_real : (U.card : ℝ) ≤
      (Real.log ((M_net ^ 2 : ℕ) : ℝ) + 1 + 1) / (ε / (384 * (n : ℝ) * (T : ℝ))) + 1 := by
    have h1 : (U.card : ℝ) ≤
        ((Nat.ceil ((Real.log ((M_net ^ 2 : ℕ) : ℝ) + 1 + 1) /
          (ε / (384 * (n : ℝ) * (T : ℝ)))) : ℕ) : ℝ) := Nat.cast_le.mpr hU_card
    have hden_pos : 0 < ε / (384 * (n : ℝ) * (T : ℝ)) := by positivity
    have h2 := Nat.ceil_lt_add_one (div_nonneg hnum_nn hden_pos.le)
    linarith only [h1, h2]
  have hdiv_rw : (Real.log ((M_net ^ 2 : ℕ) : ℝ) + 1 + 1) / (ε / (384 * (n : ℝ) * (T : ℝ))) + 1 =
      (1 / ε) * (384 * (n : ℝ) * (T : ℝ) * (Real.log ((M_net ^ 2 : ℕ) : ℝ) + 1 + 1) + ε) := by
    field_simp [hε0.ne']
  rw [hdiv_rw] at hU_le_real
  have hbracket : 384 * (n : ℝ) * (T : ℝ) * (Real.log ((M_net ^ 2 : ℕ) : ℝ) + 1 + 1) + ε ≤ W ^ 38 := by
    have hnW : (n : ℝ) ≤ W ^ 3 := hn_le.trans (pow_le_pow_left₀ hL_pos.le hL_le_W 3)
    have hTW : (T : ℝ) ≤ W := by linarith only [hT_le, hL_pos, hW_eq]
    have h384 : 384 * (n : ℝ) * (T : ℝ) ≤ W * W ^ 3 * W := by
      have h1 : 384 * (n : ℝ) ≤ W * W ^ 3 :=
        mul_le_mul (by linarith only [hW_ge]) hnW (Nat.cast_nonneg n) hW_pos.le
      exact mul_le_mul h1 hTW (Nat.cast_nonneg T) (by positivity)
    have hprod : 384 * (n : ℝ) * (T : ℝ) * (Real.log ((M_net ^ 2 : ℕ) : ℝ) + 1 + 1) ≤
        (W * W ^ 3 * W) * (3 * W ^ 32) :=
      mul_le_mul h384 hlogM2 hnum_nn (by positivity)
    have hW5_32 : (W * W ^ 3 * W) * (3 * W ^ 32) = 3 * W ^ 37 := by
      have h5 : W * W ^ 3 * W = W ^ 5 := by ring
      rw [h5, mul_left_comm, ← pow_add]
    have hW37_nn : (0 : ℝ) ≤ W ^ 37 := pow_nonneg hW_pos.le 37
    have hW37_38 : (1000 : ℝ) * W ^ 37 ≤ W ^ 38 := by
      rw [pow_succ' W 37]
      exact mul_le_mul_of_nonneg_right hW_ge hW37_nn
    have h1_37 : (1 : ℝ) ≤ W ^ 37 := one_le_pow₀ (by linarith only [hW_ge])
    linarith only [hprod, hW5_32, hW37_38, h1_37, hε_4]
  have hfinal := hU_le_real.trans (mul_le_mul_of_nonneg_left hbracket (by positivity))
  simpa only [hW_eq] using hfinal

/-! ## Part 6: Two-Unit Decomposition and `lem_approx` -/

end Sec3Helpers

/-! ## Exported Section 3 Main Theorem (`lem_approx`) -/

/-- Korsky Lemma 1.3 (`lem:approx`): given `PrimeMod4Hyp`, for sufficiently small `ε` there exists
`H ≥ 2` with `log H ≤ (log (1 / ε)) ^ C_H` such that for every `M ≥ 1` and `x ∈ ℂ` with `‖x‖ ≤ 2`,
a set `U` of at most `(1 / ε) * (log (1 / ε) + log M + 2) ^ C_rot` unit complex numbers covers all
`z ∈ ℂ` except those having `a ∈ ℤ[i]` and `1 ≤ b ≤ H` with `‖x * z - (M / b) * a‖ ≤ H`. -/
theorem lem_approx (hP4 : PrimeMod4Hyp) :
    ∃ (C_H C_rot : ℕ) (b₀ : ℝ), 0 < b₀ ∧ b₀ ≤ 1 / 4 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ b₀ →
        ∃ H : ℕ, 2 ≤ H ∧ Real.log (H : ℝ) ≤ (Real.log (1 / ε)) ^ C_H ∧
          ∀ (M : ℕ), 1 ≤ M → ∀ x : ℂ, ‖x‖ ≤ 2 →
            ∃ U : Finset ℂ,
              (∀ u ∈ U, ‖u‖ = 1) ∧
              (U.card : ℝ) ≤ (1 / ε) * (Real.log (1 / ε) + Real.log (M : ℝ) + 2) ^ C_rot ∧
              ∀ z : ℂ, (∀ u ∈ U, ¬ Hits ε u z) →
                ∃ (a : GaussianInt) (b : ℕ),
                  1 ≤ b ∧ b ≤ H ∧
                  ‖x * z - ((M : ℂ) / (b : ℂ)) * gaussToC a‖ ≤ (H : ℝ) := by
  classical
  obtain ⟨b₀, hb₀_pos, hb₀_le4, hsp⟩ := Sec3Helpers.lem_spacing hP4
  let b₀' : ℝ := min b₀ (Real.exp (-1000))
  have hb₀'_pos : 0 < b₀' := lt_min hb₀_pos (Real.exp_pos _)
  have hb₀'_le4 : b₀' ≤ 1 / 4 := (min_le_left _ _).trans hb₀_le4
  refine ⟨33, 1255, b₀', hb₀'_pos, hb₀'_le4, fun ε hε0 hεb => ?_⟩
  have hεb0 : ε ≤ b₀ := hεb.trans (min_le_left _ _)
  have hε_exp : ε ≤ Real.exp (-1000) := hεb.trans (min_le_right _ _)
  let L : ℝ := Real.log (1 / ε)
  have hL_ge : (1000 : ℝ) ≤ L := by
    have hinv : Real.exp 1000 ≤ 1 / ε := by
      rw [le_div_iff₀ hε0]
      have h1 := mul_le_mul_of_nonneg_left hε_exp (Real.exp_pos 1000).le
      rw [← Real.exp_add] at h1
      simpa using h1
    calc (1000 : ℝ) = Real.log (Real.exp 1000) := (Real.log_exp 1000).symm
      _ ≤ Real.log (1 / ε) := Real.log_le_log (Real.exp_pos _) hinv
  obtain ⟨H₀, hH₀_ge2, hlogH₀, hsp_R⟩ := hsp ε hε0 hεb0
  let H : ℕ := H₀ ^ 2
  have hH_ge2 : 2 ≤ H := by dsimp only [H]; nlinarith
  have hlogH : Real.log (H : ℝ) ≤ L ^ 33 := by
    have h1 : Real.log (H : ℝ) = 2 * Real.log (H₀ : ℝ) := by
      simp only [H, Nat.cast_pow]; rw [Real.log_pow]; simp only [Nat.cast_ofNat]
    have hlogH₀' : Real.log (H₀ : ℝ) ≤ L ^ 32 := hlogH₀
    have h2 : 2 * L ^ 32 ≤ L ^ 33 := by
      rw [pow_succ' L 32]
      exact mul_le_mul_of_nonneg_right (by linarith only [hL_ge]) (pow_nonneg (by linarith only [hL_ge]) 32)
    linarith only [h1, hlogH₀', h2]
  refine ⟨H, hH_ge2, hlogH, fun M hM x hx => ?_⟩
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM_ge1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hH₀_ge2R : (2 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast hH₀_ge2
  let R : ℝ := 4 * (M : ℝ) * (H₀ : ℝ) ^ 5
  have hR_ge2 : 2 ≤ R := by
    have h1 : (2 : ℝ) ^ 5 ≤ (H₀ : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hH₀_ge2R 5
    dsimp only [R]; nlinarith
  obtain ⟨γ, U₀, hγ_gt, hU₀_unit, hU₀_card, hU₀_cov⟩ := hsp_R R hR_ge2
  obtain ⟨u₁, u₂, hu₁, hu₂, hx12⟩ := two_unit_sum x hx
  have hxM_le : ‖x / (M : ℂ)‖ ≤ 2 := by
    rw [norm_div, Complex.norm_natCast]
    exact (div_le_self (norm_nonneg x) hM_ge1R).trans hx
  obtain ⟨u₃, u₄, hu₃, hu₄, hx34⟩ := two_unit_sum (x / (M : ℂ)) hxM_le
  let U : Finset ℂ :=
    U₀.image (· * u₁) ∪ U₀.image (· * u₂) ∪ U₀.image (· * u₃) ∪ U₀.image (· * u₄)
  refine ⟨U, ?_, ?_, ?_⟩
  · intro u hu
    simp only [U, Finset.mem_union, Finset.mem_image] at hu
    rcases hu with (((⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩) <;>
      simp [hU₀_unit v hv, hu₁, hu₂, hu₃, hu₄]
  · have hcard4 : U.card ≤ 4 * U₀.card := by
      have h1 : (U₀.image (· * u₁) ∪ U₀.image (· * u₂)).card ≤ 2 * U₀.card := by
        have := Finset.card_union_le (U₀.image (· * u₁)) (U₀.image (· * u₂))
        have ha : (U₀.image (· * u₁)).card ≤ U₀.card := Finset.card_image_le
        have hb : (U₀.image (· * u₂)).card ≤ U₀.card := Finset.card_image_le
        omega
      have h2 : (U₀.image (· * u₁) ∪ U₀.image (· * u₂) ∪ U₀.image (· * u₃)).card ≤ 3 * U₀.card := by
        have := Finset.card_union_le (U₀.image (· * u₁) ∪ U₀.image (· * u₂)) (U₀.image (· * u₃))
        have hc : (U₀.image (· * u₃)).card ≤ U₀.card := Finset.card_image_le
        omega
      have h3 := Finset.card_union_le
        (U₀.image (· * u₁) ∪ U₀.image (· * u₂) ∪ U₀.image (· * u₃)) (U₀.image (· * u₄))
      have hd : (U₀.image (· * u₄)).card ≤ U₀.card := Finset.card_image_le
      dsimp only [U]
      omega
    obtain ⟨V, hV_eq⟩ : ∃ V : ℝ, V = L + Real.log (M : ℝ) + 2 := ⟨_, rfl⟩
    obtain ⟨W, hW_eq⟩ : ∃ W : ℝ, W = Real.log (1 / ε) + Real.log R + 2 := ⟨_, rfl⟩
    have hW_eq' : W = L + Real.log R + 2 := hW_eq
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM_ge1R
    have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith only [hR_ge2])
    have hV_ge : (1000 : ℝ) ≤ V := by linarith only [hV_eq, hL_ge, hlogM_nn]
    have hL_le_V : L ≤ V := by linarith only [hV_eq, hlogM_nn]
    have hlogH₀' : Real.log (H₀ : ℝ) ≤ L ^ 32 := hlogH₀
    have hlogR_le : Real.log R ≤ 6 * L ^ 32 + Real.log (M : ℝ) := by
      have hR_eq : Real.log R = Real.log 4 + Real.log (M : ℝ) + 5 * Real.log (H₀ : ℝ) := by
        dsimp only [R]
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hM_posR.ne',
          Real.log_pow]
        simp only [Nat.cast_ofNat]
      have h4 : Real.log 4 ≤ 4 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hL1_32 : L ≤ L ^ 32 := by
        simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ L by linarith only [hL_ge]) (show 1 ≤ 32 by omega)
      linarith only [hR_eq, h4, hlogH₀', hL1_32, hL_ge]
    have hbase : W ≤ V ^ 33 := by
      have hL32 : L ^ 32 ≤ V ^ 32 := pow_le_pow_left₀ (by linarith only [hL_ge]) hL_le_V 32
      have hV1 : V ≤ V ^ 32 := by
        simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ V by linarith only [hV_ge]) (show 1 ≤ 32 by omega)
      have hV32_nn : (0 : ℝ) ≤ V ^ 32 := pow_nonneg (by linarith only [hV_ge]) 32
      have hV32_33 : (1000 : ℝ) * V ^ 32 ≤ V ^ 33 := by
        rw [pow_succ' V 32]
        exact mul_le_mul_of_nonneg_right hV_ge hV32_nn
      linarith only [hW_eq', hV_eq, hlogR_le, hL32, hV1, hV32_33, hV32_nn]
    have hpow38 : 4 * W ^ 38 ≤ V ^ 1255 := by
      have h1 : W ^ 38 ≤ (V ^ 33) ^ 38 :=
        pow_le_pow_left₀ (by linarith only [hW_eq', hL_ge, hlogR_nn]) hbase 38
      have h2 : 4 * (V ^ 33) ^ 38 ≤ V ^ 1255 := by
        rw [← pow_mul, show 33 * 38 = 1254 by norm_num, pow_succ' V 1254]
        exact mul_le_mul_of_nonneg_right (by linarith only [hV_ge]) (pow_nonneg (by linarith only [hV_ge]) 1254)
      exact (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)).trans h2
    have hcard4R : (U.card : ℝ) ≤ 4 * (U₀.card : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hcard4
    rw [← hW_eq] at hU₀_card
    have hres : (U.card : ℝ) ≤ (1 / ε) * V ^ 1255 := by
      calc (U.card : ℝ) ≤ 4 * (U₀.card : ℝ) := hcard4R
        _ ≤ 4 * ((1 / ε) * W ^ 38) :=
            mul_le_mul_of_nonneg_left hU₀_card (by norm_num)
        _ = (1 / ε) * (4 * W ^ 38) := by rw [mul_left_comm]
        _ ≤ (1 / ε) * V ^ 1255 := mul_le_mul_of_nonneg_left hpow38 (div_nonneg zero_le_one hε0.le)
    rw [hV_eq] at hres
    exact hres
  · intro z hmiss
    have hmiss_shift : ∀ (w : ℂ), ‖w‖ = 1 → (∀ u ∈ U₀, u * w ∈ U) →
        ∀ u ∈ U₀, ¬ Hits ε u (w * z) := by
      intro w hw hmem u hu hhit
      have hhit' : Hits ε (u * w) z := by
        refine ⟨by rw [norm_mul, hhit.1, hw, mul_one], ?_⟩
        simpa only [mul_assoc] using hhit.2
      exact hmiss (u * w) (hmem u hu) hhit'
    have hmem1 : ∀ u ∈ U₀, u * u₁ ∈ U := fun u hu => by
      simp only [U, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inl ⟨u, hu, rfl⟩))
    have hmem2 : ∀ u ∈ U₀, u * u₂ ∈ U := fun u hu => by
      simp only [U, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inr ⟨u, hu, rfl⟩))
    have hmem3 : ∀ u ∈ U₀, u * u₃ ∈ U := fun u hu => by
      simp only [U, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inr ⟨u, hu, rfl⟩)
    have hmem4 : ∀ u ∈ U₀, u * u₄ ∈ U := fun u hu => by
      simp only [U, Finset.mem_union, Finset.mem_image]
      exact Or.inr ⟨u, hu, rfl⟩
    obtain ⟨a₁, b₁, hb₁1, hb₁2, hγ₁, he₁⟩ := hU₀_cov (u₁ * z) (hmiss_shift u₁ hu₁ hmem1)
    obtain ⟨a₂, b₂, hb₂1, hb₂2, hγ₂, he₂⟩ := hU₀_cov (u₂ * z) (hmiss_shift u₂ hu₂ hmem2)
    obtain ⟨a₃, b₃, hb₃1, hb₃2, hγ₃, he₃⟩ := hU₀_cov (u₃ * z) (hmiss_shift u₃ hu₃ hmem3)
    obtain ⟨a₄, b₄, hb₄1, hb₄2, hγ₄, he₄⟩ := hU₀_cov (u₄ * z) (hmiss_shift u₄ hu₄ hmem4)
    have hb₁0 : ((b₁ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb₂0 : ((b₂ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb₃0 : ((b₃ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb₄0 : ((b₄ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hM0C : ((M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let Δ : GaussianInt :=
      ((b₃ * b₄ : ℕ) : GaussianInt) * ((b₂ : GaussianInt) * a₁ + (b₁ : GaussianInt) * a₂) -
      (M : GaussianInt) * ((b₁ * b₂ : ℕ) : GaussianInt) *
        ((b₄ : GaussianInt) * a₃ + (b₃ : GaussianInt) * a₄)
    have hγΔ : γ ∣ Δ :=
      dvd_sub
        (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hγ₁ _) (dvd_mul_of_dvd_right hγ₂ _)) _)
        (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hγ₃ _) (dvd_mul_of_dvd_right hγ₄ _)) _)
    let q : ℂ := gaussToC a₁ / (b₁ : ℂ) + gaussToC a₂ / (b₂ : ℂ)
    let q' : ℂ := gaussToC a₃ / (b₃ : ℂ) + gaussToC a₄ / (b₄ : ℂ)
    have hΔ_C : gaussToC Δ = ((b₁ * b₂ * b₃ * b₄ : ℕ) : ℂ) * (q - (M : ℂ) * q') := by
      simp only [Δ, q, q', map_sub, map_add, map_mul, map_natCast, Nat.cast_mul]
      field_simp [hb₁0, hb₂0, hb₃0, hb₄0]
    have hxz_q : ‖x * z - q‖ ≤ 2 * (H₀ : ℝ) := by
      have heq : x * z - q = (u₁ * z - gaussToC a₁ / (b₁ : ℂ)) + (u₂ * z - gaussToC a₂ / (b₂ : ℂ)) := by
        rw [← hx12]; simp only [q]; ring
      rw [heq]
      exact (norm_add_le _ _).trans (by linarith only [he₁, he₂])
    have hxMz_q' : ‖(x / (M : ℂ)) * z - q'‖ ≤ 2 * (H₀ : ℝ) := by
      have heq : (x / (M : ℂ)) * z - q' =
          (u₃ * z - gaussToC a₃ / (b₃ : ℂ)) + (u₄ * z - gaussToC a₄ / (b₄ : ℂ)) := by
        rw [← hx34]; simp only [q']; ring
      rw [heq]
      exact (norm_add_le _ _).trans (by linarith only [he₃, he₄])
    have hq_diff : ‖q - (M : ℂ) * q'‖ ≤ 2 * (H₀ : ℝ) + 2 * (M : ℝ) * (H₀ : ℝ) := by
      have heq : q - (M : ℂ) * q' = -(x * z - q) + (M : ℂ) * ((x / (M : ℂ)) * z - q') := by
        field_simp [hM0C]
        ring
      rw [heq]
      calc ‖-(x * z - q) + (M : ℂ) * ((x / (M : ℂ)) * z - q')‖
          ≤ ‖-(x * z - q)‖ + ‖(M : ℂ) * ((x / (M : ℂ)) * z - q')‖ := norm_add_le _ _
        _ = ‖x * z - q‖ + (M : ℝ) * ‖(x / (M : ℂ)) * z - q'‖ := by
            rw [norm_neg, norm_mul, Complex.norm_natCast]
        _ ≤ 2 * (H₀ : ℝ) + (M : ℝ) * (2 * (H₀ : ℝ)) := by
            exact add_le_add hxz_q (mul_le_mul_of_nonneg_left hxMz_q' hM_posR.le)
        _ = 2 * (H₀ : ℝ) + 2 * (M : ℝ) * (H₀ : ℝ) := by ring
    have hΔ_lt : ‖gaussToC Δ‖ < ‖gaussToC γ‖ := by
      have hb_prod : ((b₁ * b₂ * b₃ * b₄ : ℕ) : ℝ) ≤ (H₀ : ℝ) ^ 4 := by
        have hnat : b₁ * b₂ * b₃ * b₄ ≤ H₀ ^ 4 := by
          have : b₁ * b₂ * b₃ * b₄ ≤ H₀ * H₀ * H₀ * H₀ :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb₁2 hb₂2) hb₃2) hb₄2
          simpa [pow_succ, pow_zero] using this
        exact_mod_cast hnat
      have hnorm : ‖gaussToC Δ‖ ≤ R := by
        rw [hΔ_C, norm_mul, Complex.norm_natCast]
        calc ((b₁ * b₂ * b₃ * b₄ : ℕ) : ℝ) * ‖q - (M : ℂ) * q'‖
            ≤ (H₀ : ℝ) ^ 4 * (2 * (H₀ : ℝ) + 2 * (M : ℝ) * (H₀ : ℝ)) :=
              mul_le_mul hb_prod hq_diff (norm_nonneg _) (by positivity)
          _ ≤ 4 * (M : ℝ) * (H₀ : ℝ) ^ 5 := by
              have h1 : 2 * (H₀ : ℝ) + 2 * (M : ℝ) * (H₀ : ℝ) ≤ 4 * (M : ℝ) * (H₀ : ℝ) := by
                nlinarith only [hM_ge1R, hH₀_ge2R]
              have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (H₀ : ℝ) ^ 4)
              linarith only [h2,
                show (H₀ : ℝ) ^ 4 * (4 * (M : ℝ) * (H₀ : ℝ)) = 4 * (M : ℝ) * (H₀ : ℝ) ^ 5 by ring]
      exact hnorm.trans_lt hγ_gt
    have hΔ0 : Δ = 0 := by
      obtain ⟨k, hk⟩ := hγΔ
      by_cases hk0 : k = 0
      · simp [hk, hk0]
      · exfalso
        have hk_ge1 : (1 : ℝ) ≤ ‖gaussToC k‖ := norm_gaussToC_ge_one hk0
        have hge : ‖gaussToC γ‖ ≤ ‖gaussToC Δ‖ := by
          rw [hk, map_mul, norm_mul]
          exact le_mul_of_one_le_right (norm_nonneg _) hk_ge1
        linarith only [hge, hΔ_lt]
    have hq_eq : q = (M : ℂ) * q' := by
      have h0 : gaussToC Δ = 0 := by rw [hΔ0, map_zero]
      rw [hΔ_C] at h0
      have hbprod0 : ((b₁ * b₂ * b₃ * b₄ : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb₁1 hb₂1) hb₃1) hb₄1))
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hbprod0)
    let a : GaussianInt := (b₄ : GaussianInt) * a₃ + (b₃ : GaussianInt) * a₄
    let b : ℕ := b₃ * b₄
    have hb_ge1 : 1 ≤ b := Nat.mul_pos hb₃1 hb₄1
    have hb_leH : b ≤ H := by
      have : b₃ * b₄ ≤ H₀ * H₀ := Nat.mul_le_mul hb₃2 hb₄2
      simpa [b, H, sq] using this
    have hq_eq_Mb : ((M : ℂ) / (b : ℂ)) * gaussToC a = q := by
      rw [hq_eq]
      simp only [a, b, q', map_add, map_mul, map_natCast, Nat.cast_mul]
      field_simp [hb₃0, hb₄0]
    refine ⟨a, b, hb_ge1, hb_leH, ?_⟩
    rw [hq_eq_Mb]
    have h2H0 : 2 * (H₀ : ℝ) ≤ (H : ℝ) := by
      have hnat : 2 * H₀ ≤ H₀ ^ 2 := by nlinarith only [hH₀_ge2]
      exact_mod_cast hnat
    exact hxz_q.trans h2H0

end PyjamaUpper
