import Mathlib
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.Common
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.IncompleteKloosterman
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.Range1
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.SmoothPoisson
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.VaughanTypeI
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.VaughanCombine
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.DispersionCore
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.DispersionOffDiag

open Finset BigOperators

namespace SwitchSqrt

/-- Truncated Poisson approximation for the AP bump sum over (r * q1) mod d = 2 mod d. -/
private lemma ap_cong_bump_poisson_err
    {C_P : ℝ}
    (hPois : ∀ (d : ℕ), 1 ≤ d → ∀ (a : ℤ) (R₀ L : ℝ), 0 < L → ∀ (M : ℕ), 1 ≤ M →
      ‖(∑' m : ℤ, bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / L)) -
        ((L / (d : ℝ) : ℝ) : ℂ) *
          ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            bumpHat ((h : ℝ) * L / (d : ℝ)) * eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖ ≤
        C_P * ((d : ℝ) / ((M : ℝ) * L)) ^ 59)
    {R₁ R₂ d q₁ H : ℕ} {R₀ : ℝ}
    (hd : 1 ≤ d) (hR : R₁ < R₂) (hH : 1 ≤ H)
    (hcop : Nat.Coprime q₁ d) (hR₀ : 0 ≤ R₀) (hN : R₀ + 3 * ((R₂ - R₁ : ℕ) : ℝ) ≤ ((2 * R₂ : ℕ) : ℝ)) :
    let L := R₂ - R₁
    let Hset := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
    ‖((∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => (r * q₁) % d = 2 % d),
        bumpFun (((r : ℝ) - R₀) / (L : ℝ)) : ℝ) : ℂ) -
      ((((L : ℝ) / (d : ℝ)) * (bumpHat 0).re : ℝ) : ℂ) -
      (((L : ℝ) / (d : ℝ) : ℝ) : ℂ) * ∑ h ∈ Hset,
        bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
          kloosPhase (2 * h) q₁ d‖ ≤
      C_P * ((d : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59 := by
  intro L Hset
  let : NeZero d := ⟨by omega⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by dsimp only [L]; omega)
  let a : ℕ := (2 * ((q₁ : ZMod d)⁻¹).val) % d
  have ha_lt : a < d := Nat.mod_lt _ (by omega)
  have hfilt_eq : (Finset.Icc 1 (2 * R₂)).filter (fun r => (r * q₁) % d = 2 % d) =
      (Finset.Icc 1 (2 * R₂)).filter (fun r => r % d = a) := by
    ext r
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    have hu : IsUnit (q₁ : ZMod d) := (ZMod.isUnit_iff_coprime q₁ d).mpr hcop
    have ha_zmod : (a : ZMod d) = (2 : ZMod d) * (q₁ : ZMod d)⁻¹ := by
      dsimp only [a]
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]; norm_cast
    constructor
    · intro hmod
      have hz : (r : ZMod d) * (q₁ : ZMod d) = (2 : ZMod d) := by
        have h := (ZMod.natCast_eq_natCast_iff' (r * q₁) 2 d).mpr hmod
        simpa [Nat.cast_mul] using h
      have hrz : (r : ZMod d) = (a : ZMod d) := by
        rw [ha_zmod, ← hz, mul_assoc, ZMod.mul_inv_of_unit _ hu, mul_one]
      have hrm := (ZMod.natCast_eq_natCast_iff' r a d).mp hrz
      rwa [Nat.mod_eq_of_lt ha_lt] at hrm
    · intro hmod
      have hrz : (r : ZMod d) = (a : ZMod d) := by
        apply (ZMod.natCast_eq_natCast_iff' r a d).mpr
        rw [hmod, Nat.mod_eq_of_lt ha_lt]
      have hz : ((r * q₁ : ℕ) : ZMod d) = (2 : ZMod d) := by
        rw [Nat.cast_mul, hrz, ha_zmod, mul_assoc, ZMod.inv_mul_of_unit _ hu, mul_one]
      exact (ZMod.natCast_eq_natCast_iff' (r * q₁) 2 d).mp hz
  have hsum_tsum : ((∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => (r * q₁) % d = 2 % d),
        bumpFun (((r : ℝ) - R₀) / (L : ℝ)) : ℝ) : ℂ) =
      ∑' m : ℤ, bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / (L : ℝ)) := by
    rw [hfilt_eq, Complex.ofReal_sum]
    exact finset_ap_bump_eq_tsum d a (2 * R₂) hd ha_lt R₀ (L : ℝ) hR₀ hL_pos hN
  -- Split Icc (-H) H into h = 0 and Hset.
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hHset_eq : Hset = (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0 := by
    ext h; simp only [Hset, Finset.mem_filter, Finset.mem_erase]; tauto
  obtain ⟨c_real, _, _, hc_eq⟩ := bumpHat_zero_real
  have hsum_split :
      (((L : ℝ) / (d : ℝ) : ℝ) : ℂ) *
        ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (((h : ℝ) * (((a : ℤ) : ℝ) - R₀)) / (d : ℝ)) =
      ((((L : ℝ) / (d : ℝ)) * (bumpHat 0).re : ℝ) : ℂ) +
      (((L : ℝ) / (d : ℝ) : ℝ) : ℂ) * ∑ h ∈ Hset,
        bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
          kloosPhase (2 * h) q₁ d := by
    rw [← Finset.add_sum_erase _ _ h0_mem, ← hHset_eq, mul_add]
    congr 1
    · simp only [Int.cast_zero, zero_mul, zero_div, eC_zero, mul_one, hc_eq, Complex.ofReal_re, Complex.ofReal_mul]
    · congr 1; apply Finset.sum_congr rfl; intro h _
      have heC_eq : eC (((h : ℝ) * (((a : ℤ) : ℝ) - R₀)) / (d : ℝ)) =
          eC (-(h : ℝ) * R₀ / (d : ℝ)) * kloosPhase (2 * h) q₁ d := by
        rw [kloosPhase_eq_eC, ← eC_add]
        have ha_div : (d : ℤ) ∣ ((a : ℤ) - 2 * (((q₁ : ZMod d)⁻¹).val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
          dsimp only [a]; rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]; norm_cast; ring
        obtain ⟨m, hm⟩ := ha_div
        apply eC_eq_of_int_sub (k := h * m)
        have hdR : (d : ℝ) ≠ 0 := by positivity
        have hmR : (a : ℝ) - 2 * (((q₁ : ZMod d)⁻¹).val : ℝ) = (d : ℝ) * (m : ℝ) := by exact_mod_cast hm
        push_cast; field_simp [hdR]; linear_combination (h : ℝ) * hmR
      rw [heC_eq]; ring
  have hPois_d := hPois d hd (a : ℤ) R₀ (L : ℝ) hL_pos H hH
  rw [hsum_tsum]
  have heq : (∑' m : ℤ, bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / (L : ℝ))) -
        ((((L : ℝ) / (d : ℝ)) * (bumpHat 0).re : ℝ) : ℂ) -
        (((L : ℝ) / (d : ℝ) : ℝ) : ℂ) * ∑ h ∈ Hset,
          bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) * kloosPhase (2 * h) q₁ d =
      (∑' m : ℤ, bumpC ((((a : ℤ) : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / (L : ℝ))) -
        (((L : ℝ) / (d : ℝ) : ℝ) : ℂ) *
          ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (((h : ℝ) * (((a : ℤ) : ℝ) - R₀)) / (d : ℝ)) := by
    rw [hsum_split]; push_cast; ring
  rw [heq]
  exact hPois_d

/-- Truncated Poisson approximation for the coprime bump sum over Coprime r d. -/
private lemma coprime_bump_poisson_err
    {C_P : ℝ}
    (hPois : ∀ (d : ℕ), 1 ≤ d → ∀ (a : ℤ) (R₀ L : ℝ), 0 < L → ∀ (M : ℕ), 1 ≤ M →
      ‖(∑' m : ℤ, bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / L)) -
        ((L / (d : ℝ) : ℝ) : ℂ) *
          ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            bumpHat ((h : ℝ) * L / (d : ℝ)) * eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖ ≤
        C_P * ((d : ℝ) / ((M : ℝ) * L)) ^ 59)
    {R₁ R₂ d H : ℕ} {R₀ : ℝ}
    (hd : 1 ≤ d) (hR : R₁ < R₂) (hH : 1 ≤ H)
    (hR₀ : 0 ≤ R₀) (hN : R₀ + 3 * ((R₂ - R₁ : ℕ) : ℝ) ≤ ((2 * R₂ : ℕ) : ℝ)) :
    let L := R₂ - R₁
    let Hset := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
    ‖((∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => Nat.Coprime r d),
        bumpFun (((r : ℝ) - R₀) / (L : ℝ)) : ℝ) : ℂ) -
      ((((L : ℝ) / (d : ℝ)) * (bumpHat 0).re * (Nat.totient d : ℝ) : ℝ) : ℂ) -
      (((L : ℝ) / (d : ℝ) : ℝ) : ℂ) * ∑ h ∈ Hset,
        bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
          ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
            eC (((h : ℝ) * (a : ℝ)) / (d : ℝ))‖ ≤
      C_P * (Nat.totient d : ℝ) * ((d : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59 := by
  intro L Hset
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by dsimp only [L]; omega)
  let Cop := (Finset.range d).filter (fun a => Nat.Coprime a d)
  have hCop_card : Cop.card = Nat.totient d := by
    dsimp only [Cop]; rw [Nat.totient_eq_card_coprime]; congr 1; ext a; simp [Nat.coprime_comm]
  have hmaps : ∀ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => Nat.Coprime r d), r % d ∈ Cop := by
    intro r hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r (by omega)), ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
    exact (Finset.mem_filter.mp hr).2.gcd_eq_one
  have hfib : ((∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => Nat.Coprime r d),
        bumpFun (((r : ℝ) - R₀) / (L : ℝ)) : ℝ) : ℂ) =
      ∑ a ∈ Cop, ∑' m : ℤ, bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / (L : ℝ)) := by
    rw [Complex.ofReal_sum, ← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl; intro a ha
    have ha_lt : a < d := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have ha_cop : Nat.Coprime a d := (Finset.mem_filter.mp ha).2
    have hfilt : ((Finset.Icc 1 (2 * R₂)).filter (fun r => Nat.Coprime r d)).filter (fun r => r % d = a) =
        (Finset.Icc 1 (2 * R₂)).filter (fun r => r % d = a) := by
      ext r; simp only [Finset.mem_filter]
      refine ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, ?_⟩, h3⟩⟩
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h3]
      exact (Nat.gcd_comm d a ▸ ha_cop.gcd_eq_one)
    rw [hfilt]
    exact finset_ap_bump_eq_tsum d a (2 * R₂) hd ha_lt R₀ (L : ℝ) hR₀ hL_pos hN
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hHset_eq : Hset = (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0 := by
    ext h; simp only [Hset, Finset.mem_filter, Finset.mem_erase]; tauto
  obtain ⟨c_real, _, _, hc_eq⟩ := bumpHat_zero_real
  have hmain_eq :
      ((((L : ℝ) / (d : ℝ)) * (bumpHat 0).re * (Nat.totient d : ℝ) : ℝ) : ℂ) +
      (((L : ℝ) / (d : ℝ) : ℝ) : ℂ) * ∑ h ∈ Hset,
        bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
          ∑ a ∈ Cop, eC (((h : ℝ) * (a : ℝ)) / (d : ℝ)) =
      ∑ a ∈ Cop, (((L : ℝ) / (d : ℝ) : ℝ) : ℂ) *
        ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (((h : ℝ) * (((a : ℤ) : ℝ) - R₀)) / (d : ℝ)) := by
    have hsplit_a : ∀ a ∈ Cop,
        (((L : ℝ) / (d : ℝ) : ℝ) : ℂ) *
          ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (((h : ℝ) * (((a : ℤ) : ℝ) - R₀)) / (d : ℝ)) =
        ((((L : ℝ) / (d : ℝ)) * (bumpHat 0).re : ℝ) : ℂ) +
        (((L : ℝ) / (d : ℝ) : ℝ) : ℂ) * ∑ h ∈ Hset,
          bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
            eC (((h : ℝ) * (a : ℝ)) / (d : ℝ)) := by
      intro a _
      rw [← Finset.add_sum_erase _ _ h0_mem, ← hHset_eq, mul_add]
      have h0_term : (((L : ℝ) / (d : ℝ) : ℝ) : ℂ) *
            (bumpHat (((0 : ℤ) : ℝ) * (L : ℝ) / (d : ℝ)) * eC ((((0 : ℤ) : ℝ) * (((a : ℤ) : ℝ) - R₀)) / (d : ℝ))) =
          ((((L : ℝ) / (d : ℝ)) * (bumpHat 0).re : ℝ) : ℂ) := by
        simp only [Int.cast_zero, zero_mul, zero_div, eC_zero, mul_one, hc_eq, Complex.ofReal_re, Complex.ofReal_mul]
      have hrest_term : (((L : ℝ) / (d : ℝ) : ℝ) : ℂ) *
            ∑ h ∈ Hset, bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (((h : ℝ) * (((a : ℤ) : ℝ) - R₀)) / (d : ℝ)) =
          (((L : ℝ) / (d : ℝ) : ℝ) : ℂ) * ∑ h ∈ Hset,
            bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
              eC (((h : ℝ) * (a : ℝ)) / (d : ℝ)) := by
        apply congrArg ((((L : ℝ) / (d : ℝ) : ℝ) : ℂ) * ·)
        apply Finset.sum_congr rfl; intro h _
        have he : eC (((h : ℝ) * (((a : ℤ) : ℝ) - R₀)) / (d : ℝ)) =
            eC (-(h : ℝ) * R₀ / (d : ℝ)) * eC (((h : ℝ) * (a : ℝ)) / (d : ℝ)) := by
          rw [← eC_add]; apply congrArg eC; push_cast; ring
        rw [he]; ring
      exact congrArg₂ (· + ·) h0_term hrest_term
    rw [Finset.sum_congr rfl hsplit_a, Finset.sum_add_distrib, Finset.sum_const, hCop_card, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_comm]
    apply congrArg₂ (· + ·)
    · push_cast; ring
    · apply congrArg ((((L : ℝ) / (d : ℝ) : ℝ) : ℂ) * ·)
      apply Finset.sum_congr rfl; intro h _
      rw [Finset.mul_sum]
  rw [hfib]
  have hsub_eq :
      (∑ a ∈ Cop, ∑' m : ℤ, bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / (L : ℝ))) -
        ((((L : ℝ) / (d : ℝ)) * (bumpHat 0).re * (Nat.totient d : ℝ) : ℝ) : ℂ) -
        (((L : ℝ) / (d : ℝ) : ℝ) : ℂ) * ∑ h ∈ Hset,
          bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
            ∑ a ∈ Cop, eC (((h : ℝ) * (a : ℝ)) / (d : ℝ)) =
      ∑ a ∈ Cop, ((∑' m : ℤ, bumpC ((((a : ℤ) : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / (L : ℝ))) -
        (((L : ℝ) / (d : ℝ) : ℝ) : ℂ) *
          ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (((h : ℝ) * (((a : ℤ) : ℝ) - R₀)) / (d : ℝ))) := by
    rw [Finset.sum_sub_distrib, ← hmain_eq]
    have hcast : ∀ a ∈ Cop, (∑' m : ℤ, bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / (L : ℝ))) =
        ∑' m : ℤ, bumpC ((((a : ℤ) : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / (L : ℝ)) := fun a _ => by push_cast; rfl
    rw [Finset.sum_congr rfl hcast]; ring
  rw [hsub_eq]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a ∈ Cop, _ ≤ ∑ _a ∈ Cop, (C_P * ((d : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59) :=
        Finset.sum_le_sum fun a _ => hPois d hd (a : ℤ) R₀ (L : ℝ) hL_pos H hH
    _ = (Cop.card : ℝ) * (C_P * ((d : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = C_P * (Nat.totient d : ℝ) * ((d : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59 := by rw [hCop_card]; ring

/-- Bound for V^{Err1} using div_totient_trunc_bound (parameter Z) and smooth_d_kloosterman_ap_bound. -/
private lemma dispersion_V_err1_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ (R₁ R₂ Q₁ Q₂ D H Z : ℕ) (R₀ : ℝ),
      4 ≤ D → R₁ < R₂ → Q₁ < Q₂ → 0 ≤ R₀ →
      1 ≤ H → 1 ≤ Z → 3 * D < Q₁ → 2 * H < Q₁ → 2 * Z < Q₁ →
      let L := R₂ - R₁
      let Jp := (Finset.Ioc Q₁ Q₂).filter Nat.Prime
      let Dsupp := (Finset.Icc 1 (3 * D)).filter Odd
      let Hset := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
      ‖∑ d ∈ Dsupp, ((bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) *
          ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
        ∑ q₁ ∈ Jp, ∑ h ∈ Hset,
          bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
            kloosPhase (2 * h) q₁ d‖ ≤
        C * ((L : ℝ) / (D : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 *
          (((Real.log (Z : ℝ) + 1) / (D : ℝ)) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
              (H : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3) +
           (H : ℝ) * ((Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / (Z : ℝ) +
              ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ))) := by
  obtain ⟨C_S, hCS, hSmooth⟩ := smooth_d_kloosterman_ap_bound
  obtain ⟨C₀, _, _, hC₀, _, _, hwk_bd⟩ := weightKernel_deriv_bounds
  obtain ⟨C_τ, hCτ, htau⟩ := tau_le_const_rpow (1 / 5000 : ℝ) (by norm_num)
  let C_tot : ℝ := max C_S (72 * C₀ * (1 + C_τ ^ 2))
  refine ⟨C_tot, by dsimp only [C_tot]; positivity, ?_⟩
  intro R₁ R₂ Q₁ Q₂ D H Z R₀ hD hR hQ hR₀ hH hZ hQ_gt h2H h2Z L Jp Dsupp Hset
  have hL_pos : 1 ≤ L := by dsimp only [L]; omega
  -- Rewrite each term using weightKernel and d / phi(d) = sum_{e <= Z, rad e | d} 1/e + rem(d).
  let rem (d : ℕ) : ℝ := (d : ℝ) / (Nat.totient d : ℝ) -
    ∑ e ∈ (Finset.Icc 1 Z).filter (fun e => rad e ∣ d), (1 : ℝ) / (e : ℝ)
  let W_k (h : ℤ) (d : ℕ) : ℂ :=
    weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ))
  let S_main : ℂ :=
    ∑ e ∈ (Finset.Icc 1 Z).filter (fun e => Odd (rad e)),
      ((1 / (e : ℝ) : ℝ) : ℂ) *
        ∑ h ∈ Hset, ∑ q₁ ∈ Jp, ∑ d ∈ (Finset.Icc 1 (3 * D)).filter (fun d => Odd d ∧ rad e ∣ d),
          ((1 / (d : ℝ) : ℝ) : ℂ) * W_k h d * kloosPhase (2 * h) q₁ d
  let S_rem : ℂ :=
    ∑ d ∈ Dsupp, ((rem d * (1 / (d : ℝ)) : ℝ) : ℂ) *
      ∑ q₁ ∈ Jp, ∑ h ∈ Hset, W_k h d * kloosPhase (2 * h) q₁ d
  have hV_split :
      (∑ d ∈ Dsupp, ((bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) *
          ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
        ∑ q₁ ∈ Jp, ∑ h ∈ Hset,
          bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
            kloosPhase (2 * h) q₁ d) =
      ((((L : ℝ) / (D : ℝ)) * (Jp.card : ℝ) : ℝ) : ℂ) * (S_main + S_rem) := by
    have hwk_eq : ∀ d ∈ Dsupp, ∀ h : ℤ,
        ((bumpFun ((d : ℝ) / (D : ℝ)) * ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
          (bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ))) =
        (((L : ℝ) / (D : ℝ) : ℝ) : ℂ) * W_k h d := by
      intro d hd h
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
      dsimp only [W_k, weightKernel]
      have h1 : ((h : ℝ) * (L : ℝ) / (D : ℝ)) / ((d : ℝ) / (D : ℝ)) = (h : ℝ) * (L : ℝ) / (d : ℝ) := by
        field_simp [hD_pos.ne', hd_pos.ne']
      have h2 : -((h : ℝ) * R₀ / (D : ℝ)) / ((d : ℝ) / (D : ℝ)) = -(h : ℝ) * R₀ / (d : ℝ) := by
        field_simp [hD_pos.ne', hd_pos.ne']
      have h3 : (bumpFun ((d : ℝ) / (D : ℝ)) * ((L : ℝ) / (d : ℝ)) : ℝ) =
          ((L : ℝ) / (D : ℝ)) * (bumpFun ((d : ℝ) / (D : ℝ)) / ((d : ℝ) / (D : ℝ))) := by
        field_simp [hD_pos.ne', hd_pos.ne']
      rw [h1, h2, h3, Complex.ofReal_mul]; ring
    have hSmain_rew : S_main =
        ∑ d ∈ Dsupp,
          ((∑ e ∈ (Finset.Icc 1 Z).filter (fun e => rad e ∣ d), (1 : ℝ) / (e : ℝ) : ℝ) : ℂ) *
          ((1 / (d : ℝ) : ℝ) : ℂ) *
          ∑ q₁ ∈ Jp, ∑ h ∈ Hset, W_k h d * kloosPhase (2 * h) q₁ d := by
      let G (d : ℕ) : ℂ := ((1 / (d : ℝ) : ℝ) : ℂ) * ∑ q₁ ∈ Jp, ∑ h ∈ Hset, W_k h d * kloosPhase (2 * h) q₁ d
      have h1 : ∀ e ∈ (Finset.Icc 1 Z).filter (fun e => Odd (rad e)),
          (∑ h ∈ Hset, ∑ q₁ ∈ Jp, ∑ d ∈ (Finset.Icc 1 (3 * D)).filter (fun d => Odd d ∧ rad e ∣ d),
            ((1 / (d : ℝ) : ℝ) : ℂ) * W_k h d * kloosPhase (2 * h) q₁ d) =
          ∑ d ∈ Dsupp, if rad e ∣ d then G d else 0 := by
        intro e _
        have hfilt : (Finset.Icc 1 (3 * D)).filter (fun d => Odd d ∧ rad e ∣ d) =
            Dsupp.filter (fun d => rad e ∣ d) := by
          ext d; simp only [Dsupp, Finset.mem_filter]; tauto
        rw [hfilt]
        have hsw : (∑ h ∈ Hset, ∑ q₁ ∈ Jp, ∑ d ∈ Dsupp.filter (fun d => rad e ∣ d),
              ((1 / (d : ℝ) : ℝ) : ℂ) * W_k h d * kloosPhase (2 * h) q₁ d) =
            ∑ d ∈ Dsupp.filter (fun d => rad e ∣ d), G d := by
          have hq : ∀ h ∈ Hset,
              (∑ q₁ ∈ Jp, ∑ d ∈ Dsupp.filter (fun d => rad e ∣ d),
                ((1 / (d : ℝ) : ℝ) : ℂ) * W_k h d * kloosPhase (2 * h) q₁ d) =
              ∑ d ∈ Dsupp.filter (fun d => rad e ∣ d),
                ∑ q₁ ∈ Jp, ((1 / (d : ℝ) : ℝ) : ℂ) * W_k h d * kloosPhase (2 * h) q₁ d :=
            fun h _ => Finset.sum_comm
          rw [Finset.sum_congr rfl hq, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro d _
          rw [Finset.sum_comm]
          dsimp only [G]; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro q₁ _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro h _; ring
        rw [hsw, Finset.sum_filter (s := Dsupp)]
      dsimp only [S_main]
      rw [Finset.sum_congr rfl fun e he => by rw [h1 e he]]
      have hpush : ∀ e : ℕ, ((1 / (e : ℝ) : ℝ) : ℂ) * ∑ d ∈ Dsupp, (if rad e ∣ d then G d else 0) =
          ∑ d ∈ Dsupp, if rad e ∣ d then ((1 / (e : ℝ) : ℝ) : ℂ) * G d else 0 := by
        intro e; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; split_ifs <;> simp
      simp_rw [hpush]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d hd
      have hd_odd : Odd d := (Finset.mem_filter.mp hd).2
      rw [← Finset.sum_filter, ← Finset.sum_mul, Complex.ofReal_sum]
      have hset_eq : ((Finset.Icc 1 Z).filter (fun e => Odd (rad e))).filter (fun e => rad e ∣ d) =
          (Finset.Icc 1 Z).filter (fun e => rad e ∣ d) := by
        ext e; simp only [Finset.mem_filter]
        refine ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, ?_⟩, h3⟩⟩
        obtain ⟨k, hk⟩ := h3
        rcases Nat.even_or_odd (rad e) with ⟨m, hm⟩ | ho
        · exfalso; obtain ⟨j, hj⟩ := hd_odd
          have : d = 2 * (m * k) := by rw [hk, hm]; ring
          omega
        · exact ho
      rw [hset_eq]; dsimp only [G]; ring
    rw [hSmain_rew, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hphi_split : ((Jp.card : ℝ) / (Nat.totient d : ℝ)) =
        (Jp.card : ℝ) * (((∑ e ∈ (Finset.Icc 1 Z).filter (fun e => rad e ∣ d), (1 : ℝ) / (e : ℝ)) + rem d) * (1 / (d : ℝ))) := by
      dsimp only [rem]; field_simp [hd_pos.ne']; ring
    have hinner : ∑ q₁ ∈ Jp, ∑ h ∈ Hset,
          ((bumpFun ((d : ℝ) / (D : ℝ)) * ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
            (bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
              kloosPhase (2 * h) q₁ d) =
        (((L : ℝ) / (D : ℝ) : ℝ) : ℂ) * ∑ q₁ ∈ Jp, ∑ h ∈ Hset, W_k h d * kloosPhase (2 * h) q₁ d := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro h _
      rw [← mul_assoc, hwk_eq d hd h]; ring
    calc ((bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) * ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
            ∑ q₁ ∈ Jp, ∑ h ∈ Hset, bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
              kloosPhase (2 * h) q₁ d
        = (((Jp.card : ℝ) / (Nat.totient d : ℝ) : ℝ) : ℂ) *
            ∑ q₁ ∈ Jp, ∑ h ∈ Hset, ((bumpFun ((d : ℝ) / (D : ℝ)) * ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
              (bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) * kloosPhase (2 * h) q₁ d) := by
          have hL : ((bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) * ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
                ∑ q₁ ∈ Jp, ∑ h ∈ Hset, bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
                  kloosPhase (2 * h) q₁ d =
              ∑ q₁ ∈ Jp, ∑ h ∈ Hset,
                ((bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) * ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
                  (bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) * kloosPhase (2 * h) q₁ d) := by
            simp_rw [Finset.mul_sum]
          have hR : (((Jp.card : ℝ) / (Nat.totient d : ℝ) : ℝ) : ℂ) *
                ∑ q₁ ∈ Jp, ∑ h ∈ Hset, ((bumpFun ((d : ℝ) / (D : ℝ)) * ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
                  (bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) * kloosPhase (2 * h) q₁ d) =
              ∑ q₁ ∈ Jp, ∑ h ∈ Hset,
                (((Jp.card : ℝ) / (Nat.totient d : ℝ) : ℝ) : ℂ) *
                  (((bumpFun ((d : ℝ) / (D : ℝ)) * ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
                    (bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) * kloosPhase (2 * h) q₁ d)) := by
            simp_rw [Finset.mul_sum]
          rw [hL, hR]
          apply Finset.sum_congr rfl; intro q₁ _
          apply Finset.sum_congr rfl; intro h _
          push_cast; ring
      _ = (((Jp.card : ℝ) / (Nat.totient d : ℝ) : ℝ) : ℂ) *
            ((((L : ℝ) / (D : ℝ) : ℝ) : ℂ) * ∑ q₁ ∈ Jp, ∑ h ∈ Hset, W_k h d * kloosPhase (2 * h) q₁ d) := by
          rw [hinner]
      _ = _ := by rw [hphi_split]; push_cast; ring
  -- Bound ||S_main|| via smooth_d_kloosterman_ap_bound (m = rad e, p = 1) + sum_{e <= Z} 1/e <= log Z + 1.
  have hSmain_bd : ‖S_main‖ ≤
      C_S * ((Real.log (Z : ℝ) + 1) / (D : ℝ)) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
        (H : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3) := by
    dsimp only [S_main]
    refine (norm_sum_le _ _).trans ?_
    have hper_e : ∀ e ∈ (Finset.Icc 1 Z).filter (fun e => Odd (rad e)),
        ‖((1 / (e : ℝ) : ℝ) : ℂ) *
          ∑ h ∈ Hset, ∑ q₁ ∈ Jp, ∑ d ∈ (Finset.Icc 1 (3 * D)).filter (fun d => Odd d ∧ rad e ∣ d),
            ((1 / (d : ℝ) : ℝ) : ℂ) * W_k h d * kloosPhase (2 * h) q₁ d‖ ≤
        (1 / (e : ℝ)) * (C_S * (1 / (D : ℝ)) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
          (H : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3)) := by
      intro e he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
      have heZ : e ≤ Z := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).2
      have hrad_odd : Odd (rad e) := (Finset.mem_filter.mp he).2
      have hrad_pos : 1 ≤ rad e := rad_pos e
      have hrad_le : rad e ≤ Z := (rad_le_self he1).trans heZ
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (e : ℝ))]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hsm := hSmooth D L H (rad e) Q₁ Q₂ R₀ 1 hD hL_pos hH hrad_pos hrad_odd hQ hQ_gt h2H (by omega) hR₀
      simpa [W_k, Hset, Jp] using hsm
    have hsum_inv : ∑ e ∈ (Finset.Icc 1 Z).filter (fun e => Odd (rad e)), (1 : ℝ) / (e : ℝ) ≤
        Real.log (Z : ℝ) + 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans
        (sum_inv_Icc_le_log_add_one Z hZ)
    have hlogQ2_nn : 0 ≤ Real.log (Q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q₂ by omega))
    calc ∑ e ∈ (Finset.Icc 1 Z).filter (fun e => Odd (rad e)), _
        ≤ ∑ e ∈ (Finset.Icc 1 Z).filter (fun e => Odd (rad e)),
            (1 / (e : ℝ)) * (C_S * (1 / (D : ℝ)) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
              (H : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3)) :=
          Finset.sum_le_sum hper_e
      _ = (∑ e ∈ (Finset.Icc 1 Z).filter (fun e => Odd (rad e)), (1 : ℝ) / (e : ℝ)) *
            (C_S * (1 / (D : ℝ)) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
              (H : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3)) := by
          rw [← Finset.sum_mul]
      _ ≤ (Real.log (Z : ℝ) + 1) * (C_S * (1 / (D : ℝ)) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
              (H : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3)) :=
          mul_le_mul_of_nonneg_right hsum_inv (by positivity)
      _ = C_S * ((Real.log (Z : ℝ) + 1) / (D : ℝ)) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
            (H : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3) := by ring
  -- Bound ||S_rem|| trivially via div_totient_trunc_bound.
  have hJp_le : (Jp.card : ℝ) ≤ ((Q₂ - Q₁ : ℕ) : ℝ) := by
    have h1 := Finset.card_filter_le (Finset.Ioc Q₁ Q₂) Nat.Prime
    rw [Nat.card_Ioc] at h1; exact_mod_cast h1
  have hH_card : (Hset.card : ℝ) ≤ 2 * (H : ℝ) := by
    have hsub : Hset ⊆ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0 := fun h hh =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hh).2, (Finset.mem_filter.mp hh).1⟩
    have h0 : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hc : Hset.card ≤ 2 * H := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem h0, Int.card_Icc] at h1; omega
    exact_mod_cast hc
  have hSrem_bd : ‖S_rem‖ ≤
      72 * C₀ * (1 + C_τ ^ 2) * ((Q₂ - Q₁ : ℕ) : ℝ) * (H : ℝ) *
        ((Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / (Z : ℝ) +
         ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ)) := by
    dsimp only [S_rem]
    refine (norm_sum_le _ _).trans ?_
    have hper_d : ∀ d ∈ Dsupp,
        ‖((rem d * (1 / (d : ℝ)) : ℝ) : ℂ) * ∑ q₁ ∈ Jp, ∑ h ∈ Hset, W_k h d * kloosPhase (2 * h) q₁ d‖ ≤
        (24 * C₀ * (1 + C_τ ^ 2) / (D : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) * (H : ℝ) *
          ((Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / (Z : ℝ) +
           ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ)) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hd3 : d ≤ 3 * D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      by_cases hlt : d < D / 2
      · have hw0 : ∀ h : ℤ, W_k h d = 0 := by
          intro h; dsimp only [W_k]; apply weightKernel_eq_zero_of_le
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          exact_mod_cast (show d * 2 ≤ 1 * D by omega)
        simp [hw0]; positivity
      have hd_ge : D / 2 ≤ d := by omega
      have hd_inv : (1 : ℝ) / (d : ℝ) ≤ 3 / (D : ℝ) := by
        have h1 : (D : ℝ) ≤ 3 * (d : ℝ) := by exact_mod_cast (show D ≤ 3 * d by omega)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      obtain ⟨hrem_nn, hrem_hi⟩ := div_totient_trunc_bound d Z hd1 hZ
      have hrem_bd : rem d ≤ 4 * (1 + C_τ ^ 2) *
          ((Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / (Z : ℝ) +
           ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ)) := by
        have hlog3D_nn : 0 ≤ Real.log ((3 * D : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * D by omega))
        have hlog_le : Real.log (d : ℝ) ≤ Real.log ((3 * D : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hd3)
        have hdp : (d : ℝ) / (Nat.totient d : ℝ) ≤ 2 * (Real.log ((3 * D : ℕ) : ℝ) + 1) := by
          have := div_totient_le_two_log_add_one d hd1; linarith
        have hlog2 : ((Nat.log 2 d + 1 : ℕ) : ℝ) ≤ 2 * (Real.log ((3 * D : ℕ) : ℝ) + 1) := by
          have := log2_le_two_log d hd1; rw [Nat.cast_add, Nat.cast_one]; linarith
        have hpart1 : ((d : ℝ) / (Nat.totient d : ℝ)) * ((Nat.log 2 d + 1 : ℕ) : ℝ) / (Z : ℝ) ≤
            4 * (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / (Z : ℝ) := by
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg Z)
          calc ((d : ℝ) / (Nat.totient d : ℝ)) * ((Nat.log 2 d + 1 : ℕ) : ℝ)
              ≤ (2 * (Real.log ((3 * D : ℕ) : ℝ) + 1)) * (2 * (Real.log ((3 * D : ℕ) : ℝ) + 1)) :=
                mul_le_mul hdp hlog2 (Nat.cast_nonneg _) (by positivity)
            _ = 4 * (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 := by ring
        have hpart2 : ((Nat.divisors d).card : ℝ) ^ 2 / Real.sqrt (Z : ℝ) ≤
            C_τ ^ 2 * ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ) := by
          apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
          have ht1 : ((Nat.divisors d).card : ℝ) ≤ C_τ * ((3 * D : ℕ) : ℝ) ^ (1 / 5000 : ℝ) :=
            (htau d hd1).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg d) (by exact_mod_cast hd3) (by norm_num)) hCτ.le)
          calc ((Nat.divisors d).card : ℝ) ^ 2
              ≤ (C_τ * ((3 * D : ℕ) : ℝ) ^ (1 / 5000 : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) ht1 2
            _ = C_τ ^ 2 * (((3 * D : ℕ) : ℝ) ^ (1 / 5000 : ℝ)) ^ (2 : ℝ) := by
                rw [mul_pow, Real.rpow_two]
            _ = C_τ ^ 2 * ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) := by
                rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        have h1 : 4 * (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / (Z : ℝ) ≤
            4 * (1 + C_τ ^ 2) * ((Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / (Z : ℝ)) := by
          rw [mul_div_assoc]
          have : 0 ≤ C_τ ^ 2 * ((Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / (Z : ℝ)) := by positivity
          linarith
        have h2 : C_τ ^ 2 * ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ) ≤
            4 * (1 + C_τ ^ 2) * (((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ)) := by
          have hnn : 0 ≤ ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ) := by positivity
          have : C_τ ^ 2 ≤ 4 * (1 + C_τ ^ 2) := by nlinarith [sq_nonneg C_τ]
          have hmul := mul_le_mul_of_nonneg_right this hnn
          have heq : C_τ ^ 2 * ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ) =
              C_τ ^ 2 * (((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ)) := by ring
          linarith
        dsimp only [rem]; linarith
      have hinner_bd : ‖∑ q₁ ∈ Jp, ∑ h ∈ Hset, W_k h d * kloosPhase (2 * h) q₁ d‖ ≤
          2 * C₀ * ((Q₂ - Q₁ : ℕ) : ℝ) * (H : ℝ) := by
        refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)).trans ?_
        calc ∑ q₁ ∈ Jp, ∑ h ∈ Hset, ‖W_k h d * kloosPhase (2 * h) q₁ d‖
            ≤ ∑ _q₁ ∈ Jp, ∑ _h ∈ Hset, C₀ := Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun h _ => by
              rw [norm_mul]
              exact (mul_le_of_le_one_right (norm_nonneg _) (norm_kloosPhase_le _ _ _)).trans (hwk_bd _ _ _).1
          _ = (Jp.card : ℝ) * (Hset.card : ℝ) * C₀ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ((Q₂ - Q₁ : ℕ) : ℝ) * (2 * (H : ℝ)) * C₀ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hJp_le hH_card (Nat.cast_nonneg _) (by positivity)) hC₀.le
          _ = 2 * C₀ * ((Q₂ - Q₁ : ℕ) : ℝ) * (H : ℝ) := by ring
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrem_nn (by positivity))]
      calc (rem d * (1 / (d : ℝ))) * ‖∑ q₁ ∈ Jp, ∑ h ∈ Hset, W_k h d * kloosPhase (2 * h) q₁ d‖
          ≤ (4 * (1 + C_τ ^ 2) * ((Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / (Z : ℝ) +
                ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ)) * (3 / (D : ℝ))) *
              (2 * C₀ * ((Q₂ - Q₁ : ℕ) : ℝ) * (H : ℝ)) :=
            mul_le_mul (mul_le_mul hrem_bd hd_inv (by positivity) (by positivity)) hinner_bd
              (norm_nonneg _) (by positivity)
        _ = (24 * C₀ * (1 + C_τ ^ 2) / (D : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) * (H : ℝ) *
              ((Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / (Z : ℝ) +
               ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ)) := by ring
    have hDsupp_card : (Dsupp.card : ℝ) ≤ 3 * (D : ℝ) := by
      have h1 : Dsupp.card ≤ (Finset.Icc 1 (3 * D)).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc] at h1; exact_mod_cast (show Dsupp.card ≤ 3 * D by omega)
    have hDne : (D : ℝ) ≠ 0 := by positivity
    calc ∑ d ∈ Dsupp, _
        ≤ ∑ _d ∈ Dsupp, ((24 * C₀ * (1 + C_τ ^ 2) / (D : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) * (H : ℝ) *
            ((Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / (Z : ℝ) +
             ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ))) := Finset.sum_le_sum hper_d
      _ = (Dsupp.card : ℝ) * ((24 * C₀ * (1 + C_τ ^ 2) / (D : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) * (H : ℝ) *
            ((Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / (Z : ℝ) +
             ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (D : ℝ)) * ((24 * C₀ * (1 + C_τ ^ 2) / (D : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) * (H : ℝ) *
            ((Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / (Z : ℝ) +
             ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ))) :=
          mul_le_mul_of_nonneg_right hDsupp_card (by positivity)
      _ = 72 * C₀ * (1 + C_τ ^ 2) * ((Q₂ - Q₁ : ℕ) : ℝ) * (H : ℝ) *
            ((Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / (Z : ℝ) +
             ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ)) := by field_simp [hDne]; ring
  rw [hV_split, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hlogQ2_nn : 0 ≤ Real.log (Q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q₂ by omega))
  have hlogZ_nn : 0 ≤ Real.log (Z : ℝ) := Real.log_nonneg (by exact_mod_cast hZ)
  set A1 := ((Real.log (Z : ℝ) + 1) / (D : ℝ)) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
    (H : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3)
  set A2 := (H : ℝ) * ((Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / (Z : ℝ) +
    ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ))
  have hA1_nn : 0 ≤ A1 := by dsimp only [A1]; positivity
  have hA2_nn : 0 ≤ A2 := by dsimp only [A2]; positivity
  have hsum_bd : ‖S_main + S_rem‖ ≤ C_tot * ((Q₂ - Q₁ : ℕ) : ℝ) * (A1 + A2) := by
    have h1 : ‖S_main‖ ≤ C_tot * ((Q₂ - Q₁ : ℕ) : ℝ) * A1 := by
      refine hSmain_bd.trans ?_
      have heq : C_S * ((Real.log (Z : ℝ) + 1) / (D : ℝ)) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
          (H : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3) =
          C_S * (((Q₂ - Q₁ : ℕ) : ℝ) * A1) := by dsimp only [A1]; ring
      rw [heq]; exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans_eq (by ring)
    have h2 : ‖S_rem‖ ≤ C_tot * ((Q₂ - Q₁ : ℕ) : ℝ) * A2 := by
      refine hSrem_bd.trans ?_
      have heq : 72 * C₀ * (1 + C_τ ^ 2) * ((Q₂ - Q₁ : ℕ) : ℝ) * (H : ℝ) *
          ((Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / (Z : ℝ) +
           ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ)) =
          (72 * C₀ * (1 + C_τ ^ 2)) * (((Q₂ - Q₁ : ℕ) : ℝ) * A2) := by dsimp only [A2]; ring
      rw [heq]; exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans_eq (by ring)
    calc ‖S_main + S_rem‖ ≤ ‖S_main‖ + ‖S_rem‖ := norm_add_le _ _
      _ ≤ C_tot * ((Q₂ - Q₁ : ℕ) : ℝ) * A1 + C_tot * ((Q₂ - Q₁ : ℕ) : ℝ) * A2 := add_le_add h1 h2
      _ = C_tot * ((Q₂ - Q₁ : ℕ) : ℝ) * (A1 + A2) := by ring
  calc ((L : ℝ) / (D : ℝ)) * (Jp.card : ℝ) * ‖S_main + S_rem‖
      ≤ ((L : ℝ) / (D : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) * (C_tot * ((Q₂ - Q₁ : ℕ) : ℝ) * (A1 + A2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hJp_le (by positivity)) hsum_bd (norm_nonneg _) (by positivity)
    _ = C_tot * ((L : ℝ) / (D : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (A1 + A2) := by ring

/-- Combined truncated Poisson tail bounds for W_tot, V_tot, and U_tot over Dsupp. -/
private lemma dispersion_poisson_tails_bound
    {C_P : ℝ} (hCP : 0 < C_P)
    (hPois : ∀ (d : ℕ), 1 ≤ d → ∀ (a : ℤ) (R₀ L : ℝ), 0 < L → ∀ (M : ℕ), 1 ≤ M →
      ‖(∑' m : ℤ, bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / L)) -
        ((L / (d : ℝ) : ℝ) : ℂ) *
          ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            bumpHat ((h : ℝ) * L / (d : ℝ)) * eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖ ≤
        C_P * ((d : ℝ) / ((M : ℝ) * L)) ^ 59)
    {R₁ R₂ Q₁ Q₂ D H : ℕ} {R₀ : ℝ}
    (hD : 4 ≤ D) (hR : R₁ < R₂) (hQ_gt : 4 * D < Q₁) (hH : 1 ≤ H)
    (hR₀_nn : 0 ≤ R₀) (hN_ge : R₀ + 3 * ((R₂ - R₁ : ℕ) : ℝ) ≤ ((2 * R₂ : ℕ) : ℝ)) :
    let L := R₂ - R₁
    let Jp := (Finset.Ioc Q₁ Q₂).filter Nat.Prime
    let Dsupp := (Finset.Icc 1 (3 * D)).filter Odd
    let Hset := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
    let c₀ : ℝ := (bumpHat 0).re
    let W_tot : ℝ := ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) *
      ∑ q₁ ∈ Jp, ∑ _q₂ ∈ Jp.filter (fun q₂ => q₂ % d = q₁ % d),
        ∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => (r * q₁) % d = 2 % d),
          bumpFun (((r : ℝ) - R₀) / (L : ℝ))
    let V_tot : ℝ := ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) *
      ∑ q₁ ∈ Jp, ∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => (r * q₁) % d = 2 % d),
        bumpFun (((r : ℝ) - R₀) / (L : ℝ))
    let U_tot : ℝ := ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 *
      ∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => Nat.Coprime r d),
        bumpFun (((r : ℝ) - R₀) / (L : ℝ))
    let W_MT : ℝ := ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) * ((L : ℝ) / (d : ℝ)) * c₀ *
      ∑ q₁ ∈ Jp, ((Jp.filter (fun q₂ => q₂ % d = q₁ % d)).card : ℝ)
    let V_MT : ℝ := ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) *
      ((L : ℝ) / (d : ℝ)) * c₀ * (Jp.card : ℝ)
    let U_MT : ℝ := ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 *
      ((L : ℝ) / (d : ℝ)) * c₀ * (Nat.totient d : ℝ)
    let W_diag_E1 : ℂ := (((L : ℝ) / (D : ℝ) : ℝ) : ℂ) *
      ∑ h ∈ Hset, ∑ q₁ ∈ Jp, ∑ d ∈ (Finset.Icc 1 (3 * D)).filter (fun d => Odd d ∧ 1 ∣ d),
        (1 : ℂ) * weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
          kloosPhase (2 * h) q₁ d
    let W_off_E1 : ℂ := (((L : ℝ) / (D : ℝ) : ℝ) : ℂ) *
      ∑ d ∈ Dsupp, ∑ q₁ ∈ Jp, ∑ _q₂ ∈ Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d),
        ∑ h ∈ Hset, weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
          kloosPhase (2 * h) q₁ d
    let V_E1 : ℂ := ∑ d ∈ Dsupp, ((bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) *
        ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
      ∑ q₁ ∈ Jp, ∑ h ∈ Hset,
        bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) * kloosPhase (2 * h) q₁ d
    let U_E1 : ℂ := ∑ d ∈ Dsupp, ((bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 *
        ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
      ∑ h ∈ Hset, bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
        ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d), eC (((h : ℝ) * (a : ℝ)) / (d : ℝ))
    ‖(W_tot : ℂ) - (W_MT : ℂ) - W_diag_E1 - W_off_E1‖ ≤
      9 * C_P * ((Q₂ - Q₁ : ℕ) : ℝ) * (((Q₂ - Q₁ : ℕ) : ℝ) + (D : ℝ)) *
        (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59 ∧
    ‖(V_tot : ℂ) - (V_MT : ℂ) - V_E1‖ ≤
      18 * C_P * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (Real.log ((3 * D : ℕ) : ℝ) + 1) *
        (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59 ∧
    ‖(U_tot : ℂ) - (U_MT : ℂ) - U_E1‖ ≤
      18 * C_P * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (Real.log ((3 * D : ℕ) : ℝ) + 1) *
        (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59 := by
  intro L Jp Dsupp Hset c₀ W_tot V_tot U_tot W_MT V_MT U_MT W_diag_E1 W_off_E1 V_E1 U_E1
  have hL_pos : 1 ≤ L := by dsimp only [L]; omega
  have hlog3D_nn : 0 ≤ Real.log ((3 * D : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * D by omega))
  have hJp_le : (Jp.card : ℝ) ≤ ((Q₂ - Q₁ : ℕ) : ℝ) := by
    have h1 := Finset.card_filter_le (Finset.Ioc Q₁ Q₂) Nat.Prime
    rw [Nat.card_Ioc] at h1; exact_mod_cast h1
  have hq_cop : ∀ d ∈ Dsupp, ∀ q ∈ Jp, Nat.Coprime q d := by
    intro d hd q hq
    have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hd_le : d ≤ 3 * D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
    have hq_gt : Q₁ < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
    exact hq_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos (by omega))
  have hDsupp_card : (Dsupp.card : ℝ) ≤ 3 * (D : ℝ) := by
    have h1 : Dsupp.card ≤ (Finset.Icc 1 (3 * D)).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at h1; exact_mod_cast (show Dsupp.card ≤ 3 * D by omega)
  have hpow59_le : ∀ d ∈ Dsupp, ((d : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59 ≤
      (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59 := by
    intro d hd
    have hd3 : d ≤ 3 * D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast hd3) (by positivity)) 59
  have hphi_inv_ge : ∀ d ∈ Dsupp, D / 2 ≤ d →
      (1 : ℝ) / (Nat.totient d : ℝ) ≤ 6 * (Real.log ((3 * D : ℕ) : ℝ) + 1) / (D : ℝ) := by
    intro d hd hd_ge
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hd3 : d ≤ 3 * D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    have hd_inv : (1 : ℝ) / (d : ℝ) ≤ 3 / (D : ℝ) := by
      have : (D : ℝ) ≤ 3 * (d : ℝ) := by exact_mod_cast (show D ≤ 3 * d by omega)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hdp : (d : ℝ) / (Nat.totient d : ℝ) ≤ 2 * (Real.log ((3 * D : ℕ) : ℝ) + 1) := by
      have h1 := div_totient_le_two_log_add_one d hd1
      have h2 : Real.log (d : ℝ) ≤ Real.log ((3 * D : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hd3)
      linarith
    have heq : (1 : ℝ) / (Nat.totient d : ℝ) = ((d : ℝ) / (Nat.totient d : ℝ)) * ((1 : ℝ) / (d : ℝ)) := by
      field_simp [show (d : ℝ) ≠ 0 by positivity]
    rw [heq]
    calc ((d : ℝ) / (Nat.totient d : ℝ)) * ((1 : ℝ) / (d : ℝ))
        ≤ (2 * (Real.log ((3 * D : ℕ) : ℝ) + 1)) * (3 / (D : ℝ)) :=
          mul_le_mul hdp hd_inv (by positivity) (by positivity)
      _ = 6 * (Real.log ((3 * D : ℕ) : ℝ) + 1) / (D : ℝ) := by ring
  refine ⟨?_, ?_, ?_⟩
  · -- W_tail
    have hW_E1_comb : W_diag_E1 + W_off_E1 =
        ∑ d ∈ Dsupp, ((bumpFun ((d : ℝ) / (D : ℝ)) * ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
          ∑ q₁ ∈ Jp, ∑ _q₂ ∈ Jp.filter (fun q₂ => q₂ % d = q₁ % d),
            ∑ h ∈ Hset, bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
              kloosPhase (2 * h) q₁ d := by
      have hwk_eq : ∀ d ∈ Dsupp, ∀ h : ℤ,
          (((L : ℝ) / (D : ℝ) : ℝ) : ℂ) *
            weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) =
          ((bumpFun ((d : ℝ) / (D : ℝ)) * ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
            (bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ))) := by
        intro d hd h
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
        dsimp only [weightKernel]
        have h1 : ((h : ℝ) * (L : ℝ) / (D : ℝ)) / ((d : ℝ) / (D : ℝ)) = (h : ℝ) * (L : ℝ) / (d : ℝ) := by
          field_simp [hD_pos.ne', hd_pos.ne']
        have h2 : -((h : ℝ) * R₀ / (D : ℝ)) / ((d : ℝ) / (D : ℝ)) = -(h : ℝ) * R₀ / (d : ℝ) := by
          field_simp [hD_pos.ne', hd_pos.ne']
        have h3 : (bumpFun ((d : ℝ) / (D : ℝ)) * ((L : ℝ) / (d : ℝ)) : ℝ) =
            ((L : ℝ) / (D : ℝ)) * (bumpFun ((d : ℝ) / (D : ℝ)) / ((d : ℝ) / (D : ℝ))) := by
          field_simp [hD_pos.ne', hd_pos.ne']
        rw [h1, h2, h3, Complex.ofReal_mul]; ring
      have hdiag_rew : W_diag_E1 =
          ∑ d ∈ Dsupp, ((bumpFun ((d : ℝ) / (D : ℝ)) * ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
            ∑ q₁ ∈ Jp, ∑ h ∈ Hset,
              bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) * kloosPhase (2 * h) q₁ d := by
        have hD1 : (Finset.Icc 1 (3 * D)).filter (fun d => Odd d ∧ 1 ∣ d) = Dsupp := by
          ext d; simp [Dsupp]
        dsimp only [W_diag_E1]
        rw [hD1]
        have hsw : (∑ h ∈ Hset, ∑ q₁ ∈ Jp, ∑ d ∈ Dsupp,
              (1 : ℂ) * weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
                kloosPhase (2 * h) q₁ d) =
            ∑ d ∈ Dsupp, ∑ q₁ ∈ Jp, ∑ h ∈ Hset,
              weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
                kloosPhase (2 * h) q₁ d := by
          have h1 : ∀ h ∈ Hset, (∑ q₁ ∈ Jp, ∑ d ∈ Dsupp,
                (1 : ℂ) * weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
                  kloosPhase (2 * h) q₁ d) =
              ∑ d ∈ Dsupp, ∑ q₁ ∈ Jp,
                weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
                  kloosPhase (2 * h) q₁ d := by
            intro h _; rw [Finset.sum_comm]; simp only [one_mul]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro d _; exact Finset.sum_comm
        rw [hsw, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d hd
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro q₁ _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro h _
        rw [← mul_assoc, hwk_eq d hd h]; ring
      have hoff_rew : W_off_E1 =
          ∑ d ∈ Dsupp, ((bumpFun ((d : ℝ) / (D : ℝ)) * ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
            ∑ q₁ ∈ Jp, ∑ _q₂ ∈ Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d),
              ∑ h ∈ Hset, bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
                kloosPhase (2 * h) q₁ d := by
        dsimp only [W_off_E1]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d hd
        have hL : (((L : ℝ) / (D : ℝ) : ℝ) : ℂ) *
              ∑ q₁ ∈ Jp, ∑ _q₂ ∈ Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d),
                ∑ h ∈ Hset, weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
                  kloosPhase (2 * h) q₁ d =
            ∑ q₁ ∈ Jp, ∑ _q₂ ∈ Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d), ∑ h ∈ Hset,
              (((L : ℝ) / (D : ℝ) : ℝ) : ℂ) *
                (weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
                  kloosPhase (2 * h) q₁ d) := by
          simp_rw [Finset.mul_sum]
        have hR : ((bumpFun ((d : ℝ) / (D : ℝ)) * ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
              ∑ q₁ ∈ Jp, ∑ _q₂ ∈ Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d),
                ∑ h ∈ Hset, bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
                  kloosPhase (2 * h) q₁ d =
            ∑ q₁ ∈ Jp, ∑ _q₂ ∈ Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d), ∑ h ∈ Hset,
              ((bumpFun ((d : ℝ) / (D : ℝ)) * ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
                (bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) * kloosPhase (2 * h) q₁ d) := by
          simp_rw [Finset.mul_sum]
        rw [hL, hR]
        apply Finset.sum_congr rfl; intro q₁ _
        apply Finset.sum_congr rfl; intro _q₂ _
        apply Finset.sum_congr rfl; intro h _
        rw [← mul_assoc, hwk_eq d hd h]; ring
      rw [hdiag_rew, hoff_rew, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro d _
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; apply Finset.sum_congr rfl; intro q₁ hq₁
      have hpart : Jp.filter (fun q₂ => q₂ % d = q₁ % d) =
          insert q₁ (Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d)) := by
        ext q₂; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hq2, hmod⟩
          by_cases h : q₂ = q₁
          · left; exact h
          · right; exact ⟨hq2, h, hmod⟩
        · rintro (rfl | ⟨hq2, _, hmod⟩)
          · exact ⟨hq₁, rfl⟩
          · exact ⟨hq2, hmod⟩
      have hnotmem : q₁ ∉ Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d) := by simp
      rw [hpart, Finset.sum_insert hnotmem]
    have hdiff : (W_tot : ℂ) - (W_MT : ℂ) - W_diag_E1 - W_off_E1 =
        ∑ d ∈ Dsupp, ((bumpFun ((d : ℝ) / (D : ℝ)) : ℝ) : ℂ) *
          ∑ q₁ ∈ Jp, ∑ _q₂ ∈ Jp.filter (fun q₂ => q₂ % d = q₁ % d),
            (((∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => (r * q₁) % d = 2 % d),
                bumpFun (((r : ℝ) - R₀) / (L : ℝ)) : ℝ) : ℂ) -
              ((((L : ℝ) / (d : ℝ)) * c₀ : ℝ) : ℂ) -
              (((L : ℝ) / (d : ℝ) : ℝ) : ℂ) * ∑ h ∈ Hset,
                bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) * kloosPhase (2 * h) q₁ d) := by
      have h1 : (W_tot : ℂ) - (W_MT : ℂ) - W_diag_E1 - W_off_E1 =
          (W_tot : ℂ) - (W_MT : ℂ) - (W_diag_E1 + W_off_E1) := by ring
      rw [h1, hW_E1_comb]
      dsimp only [W_tot, W_MT]
      push_cast
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro d _
      have hMT_d : ((bumpFun ((d : ℝ) / (D : ℝ)) : ℝ) : ℂ) * ((L : ℂ) / (d : ℂ)) * (c₀ : ℂ) *
            ∑ q₁ ∈ Jp, ((Jp.filter (fun q₂ => q₂ % d = q₁ % d)).card : ℂ) =
          ((bumpFun ((d : ℝ) / (D : ℝ)) : ℝ) : ℂ) *
            ∑ q₁ ∈ Jp, ∑ _q₂ ∈ Jp.filter (fun q₂ => q₂ % d = q₁ % d),
              ((L : ℂ) / (d : ℂ) * (c₀ : ℂ)) := by
        rw [mul_assoc ((bumpFun ((d : ℝ) / (D : ℝ)) : ℝ) : ℂ), mul_assoc ((bumpFun ((d : ℝ) / (D : ℝ)) : ℝ) : ℂ)]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro q₁ _
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hE1_d : ((bumpFun ((d : ℝ) / (D : ℝ)) : ℝ) : ℂ) * ((L : ℂ) / (d : ℂ)) *
            ∑ q₁ ∈ Jp, ∑ _q₂ ∈ Jp.filter (fun q₂ => q₂ % d = q₁ % d),
              ∑ h ∈ Hset, bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
                kloosPhase (2 * h) q₁ d =
          ((bumpFun ((d : ℝ) / (D : ℝ)) : ℝ) : ℂ) *
            ∑ q₁ ∈ Jp, ∑ _q₂ ∈ Jp.filter (fun q₂ => q₂ % d = q₁ % d),
              ((L : ℂ) / (d : ℂ)) * ∑ h ∈ Hset,
                bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) * kloosPhase (2 * h) q₁ d := by
        rw [mul_assoc]; congr 1
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q₁ _; exact Finset.mul_sum _ _ _
      rw [hMT_d, hE1_d, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      congr 1; apply Finset.sum_congr rfl; intro q₁ _
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    rw [hdiff]
    refine (norm_sum_le _ _).trans ?_
    let err_ap (d q₁ : ℕ) : ℂ :=
      ((∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => (r * q₁) % d = 2 % d),
          bumpFun (((r : ℝ) - R₀) / (L : ℝ)) : ℝ) : ℂ) -
        ((((L : ℝ) / (d : ℝ)) * c₀ : ℝ) : ℂ) -
        (((L : ℝ) / (d : ℝ) : ℝ) : ℂ) * ∑ h ∈ Hset,
          bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) * kloosPhase (2 * h) q₁ d
    have hper_d : ∀ d ∈ Dsupp,
        ‖((bumpFun ((d : ℝ) / (D : ℝ)) : ℝ) : ℂ) *
          ∑ q₁ ∈ Jp, ∑ _q₂ ∈ Jp.filter (fun q₂ => q₂ % d = q₁ % d), err_ap d q₁‖ ≤
        3 * C_P * ((Q₂ - Q₁ : ℕ) : ℝ) * (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) *
          (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59 := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      by_cases hlt : d < D / 2
      · have hb0 : bumpFun ((d : ℝ) / (D : ℝ)) = 0 := by
          apply bumpFun_eq_zero_of_le
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          exact_mod_cast (show d * 2 ≤ 1 * D by omega)
        rw [hb0]; simp only [zero_mul, Complex.ofReal_zero, norm_zero]; positivity
      have hd_ge : D / 2 ≤ d := by omega
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bumpFun_nonneg _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (bumpFun_le_one _)).trans ?_
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)).trans ?_
      have hq2_cnt : ∀ q₁ ∈ Jp, ((Jp.filter (fun q₂ => q₂ % d = q₁ % d)).card : ℝ) ≤
          3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1 := by
        intro q₁ _
        have hsub : Jp.filter (fun q₂ => q₂ % d = q₁ % d) ⊆ (Finset.Ioc Q₁ Q₂).filter (fun q₂ => q₂ % d = q₁ % d) :=
          fun q₂ hq₂ => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).1,
            (Finset.mem_filter.mp hq₂).2⟩
        have h1 : ((Finset.Ioc Q₁ Q₂).filter (fun q₂ => q₂ % d = q₁ % d)).card ≤ apLen Q₁ Q₂ d (q₁ % d) := by
          rw [filter_Ioc_mod_eq_image_range Q₁ Q₂ d (q₁ % d) hd1 (Nat.mod_lt q₁ (by omega))]
          exact Finset.card_image_le.trans (by rw [Finset.card_range])
        have h2 := apLen_le Q₁ Q₂ d (q₁ % d) hd1
        have hdiv : (((Q₂ - Q₁) / d : ℕ) : ℝ) ≤ 3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) := by
          have hd_inv : (1 : ℝ) / (d : ℝ) ≤ 3 / (D : ℝ) := by
            have : (D : ℝ) ≤ 3 * (d : ℝ) := by exact_mod_cast (show D ≤ 3 * d by omega)
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
          calc (((Q₂ - Q₁) / d : ℕ) : ℝ) ≤ ((Q₂ - Q₁ : ℕ) : ℝ) / (d : ℝ) := by
                rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self (Q₂ - Q₁) d
            _ = ((Q₂ - Q₁ : ℕ) : ℝ) * (1 / (d : ℝ)) := by ring
            _ ≤ ((Q₂ - Q₁ : ℕ) : ℝ) * (3 / (D : ℝ)) := mul_le_mul_of_nonneg_left hd_inv (Nat.cast_nonneg _)
            _ = 3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) := by ring
        have hleR : ((Jp.filter (fun q₂ => q₂ % d = q₁ % d)).card : ℝ) ≤ (((Q₂ - Q₁) / d : ℕ) : ℝ) + 1 := by
          exact_mod_cast ((Finset.card_le_card hsub).trans h1).trans h2
        linarith
      calc ∑ q₁ ∈ Jp, ∑ _q₂ ∈ Jp.filter (fun q₂ => q₂ % d = q₁ % d), ‖err_ap d q₁‖
          ≤ ∑ q₁ ∈ Jp, ∑ _q₂ ∈ Jp.filter (fun q₂ => q₂ % d = q₁ % d),
              (C_P * (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59) :=
            Finset.sum_le_sum fun q₁ hq₁ => Finset.sum_le_sum fun _ _ =>
              (ap_cong_bump_poisson_err hPois hd1 hR hH (hq_cop d hd q₁ hq₁) hR₀_nn hN_ge).trans
                (mul_le_mul_of_nonneg_left (hpow59_le d hd) hCP.le)
        _ ≤ ∑ _q₁ ∈ Jp, ((3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) *
              (C_P * (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59)) := by
            apply Finset.sum_le_sum; intro q₁ hq₁
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hq2_cnt q₁ hq₁) (by positivity)
        _ = (Jp.card : ℝ) * ((3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) *
              (C_P * (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Q₂ - Q₁ : ℕ) : ℝ) * ((3 * (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1)) *
              (C_P * (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59)) :=
            mul_le_mul hJp_le
              (mul_le_mul_of_nonneg_right (by rw [mul_add, ← mul_div_assoc]; linarith) (by positivity))
              (by positivity) (Nat.cast_nonneg _)
        _ = 3 * C_P * ((Q₂ - Q₁ : ℕ) : ℝ) * (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) *
              (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59 := by ring
    have hDne : (D : ℝ) ≠ 0 := by positivity
    calc ∑ d ∈ Dsupp, _
        ≤ ∑ _d ∈ Dsupp, (3 * C_P * ((Q₂ - Q₁ : ℕ) : ℝ) * (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) *
            (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59) := Finset.sum_le_sum hper_d
      _ = (Dsupp.card : ℝ) * (3 * C_P * ((Q₂ - Q₁ : ℕ) : ℝ) * (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) *
            (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (D : ℝ)) * (3 * C_P * ((Q₂ - Q₁ : ℕ) : ℝ) * (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) *
            (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59) :=
          mul_le_mul_of_nonneg_right hDsupp_card (by positivity)
      _ = 9 * C_P * ((Q₂ - Q₁ : ℕ) : ℝ) * (((Q₂ - Q₁ : ℕ) : ℝ) + (D : ℝ)) *
            (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59 := by field_simp [hDne]; ring
  · -- V_tail
    have hdiff : (V_tot : ℂ) - (V_MT : ℂ) - V_E1 =
        ∑ d ∈ Dsupp, ((bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) : ℝ) : ℂ) *
          ∑ q₁ ∈ Jp,
            (((∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => (r * q₁) % d = 2 % d),
                bumpFun (((r : ℝ) - R₀) / (L : ℝ)) : ℝ) : ℂ) -
              ((((L : ℝ) / (d : ℝ)) * c₀ : ℝ) : ℂ) -
              (((L : ℝ) / (d : ℝ) : ℝ) : ℂ) * ∑ h ∈ Hset,
                bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) * kloosPhase (2 * h) q₁ d) := by
      dsimp only [V_tot, V_MT, V_E1]; push_cast
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro d _
      have hMT : ((bumpFun ((d : ℝ) / (D : ℝ)) : ℝ) : ℂ) * ((Jp.card : ℂ) / (Nat.totient d : ℂ)) *
            ((L : ℂ) / (d : ℂ)) * (c₀ : ℂ) * (Jp.card : ℂ) =
          (((bumpFun ((d : ℝ) / (D : ℝ)) : ℝ) : ℂ) * ((Jp.card : ℂ) / (Nat.totient d : ℂ))) *
            ∑ _q₁ ∈ Jp, ((L : ℂ) / (d : ℂ) * (c₀ : ℂ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hE1 : ((bumpFun ((d : ℝ) / (D : ℝ)) : ℝ) : ℂ) * ((Jp.card : ℂ) / (Nat.totient d : ℂ)) *
            ((L : ℂ) / (d : ℂ)) * ∑ q₁ ∈ Jp, ∑ h ∈ Hset,
              bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) * kloosPhase (2 * h) q₁ d =
          (((bumpFun ((d : ℝ) / (D : ℝ)) : ℝ) : ℂ) * ((Jp.card : ℂ) / (Nat.totient d : ℂ))) *
            ∑ q₁ ∈ Jp, ((L : ℂ) / (d : ℂ)) * ∑ h ∈ Hset,
              bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) * kloosPhase (2 * h) q₁ d := by
        rw [mul_assoc (((bumpFun ((d : ℝ) / (D : ℝ)) : ℝ) : ℂ) * ((Jp.card : ℂ) / (Nat.totient d : ℂ)))]
        congr 1; exact Finset.mul_sum _ _ _
      rw [hMT, hE1, ← mul_sub, ← mul_sub]
      congr 1
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    rw [hdiff]
    refine (norm_sum_le _ _).trans ?_
    let err_ap (d q₁ : ℕ) : ℂ :=
      ((∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => (r * q₁) % d = 2 % d),
          bumpFun (((r : ℝ) - R₀) / (L : ℝ)) : ℝ) : ℂ) -
        ((((L : ℝ) / (d : ℝ)) * c₀ : ℝ) : ℂ) -
        (((L : ℝ) / (d : ℝ) : ℝ) : ℂ) * ∑ h ∈ Hset,
          bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) * kloosPhase (2 * h) q₁ d
    have hper_d : ∀ d ∈ Dsupp,
        ‖((bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) : ℝ) : ℂ) *
          ∑ q₁ ∈ Jp, err_ap d q₁‖ ≤
        (6 * C_P / (D : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (Real.log ((3 * D : ℕ) : ℝ) + 1) *
          (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59 := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      by_cases hlt : d < D / 2
      · have hb0 : bumpFun ((d : ℝ) / (D : ℝ)) = 0 := by
          apply bumpFun_eq_zero_of_le
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          exact_mod_cast (show d * 2 ≤ 1 * D by omega)
        rw [hb0]; simp only [zero_mul, Complex.ofReal_zero, norm_zero]; positivity
      have hd_ge : D / 2 ≤ d := by omega
      have hphi := hphi_inv_ge d hd hd_ge
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (bumpFun_nonneg _) (by positivity))]
      have hcoef : bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ≤
          ((Q₂ - Q₁ : ℕ) : ℝ) * (6 * (Real.log ((3 * D : ℕ) : ℝ) + 1) / (D : ℝ)) := by
        refine (mul_le_of_le_one_left (by positivity) (bumpFun_le_one _)).trans ?_
        rw [div_eq_mul_one_div]
        exact mul_le_mul hJp_le hphi (by positivity) (Nat.cast_nonneg _)
      have hsum_bd : ‖∑ q₁ ∈ Jp, err_ap d q₁‖ ≤
          ((Q₂ - Q₁ : ℕ) : ℝ) * (C_P * (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ q₁ ∈ Jp, ‖err_ap d q₁‖
            ≤ ∑ _q₁ ∈ Jp, (C_P * (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59) :=
              Finset.sum_le_sum fun q₁ hq₁ =>
                (ap_cong_bump_poisson_err hPois hd1 hR hH (hq_cop d hd q₁ hq₁) hR₀_nn hN_ge).trans
                  (mul_le_mul_of_nonneg_left (hpow59_le d hd) hCP.le)
          _ = (Jp.card : ℝ) * (C_P * (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((Q₂ - Q₁ : ℕ) : ℝ) * (C_P * (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59) :=
              mul_le_mul_of_nonneg_right hJp_le (by positivity)
      calc bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) * ‖∑ q₁ ∈ Jp, err_ap d q₁‖
          ≤ (((Q₂ - Q₁ : ℕ) : ℝ) * (6 * (Real.log ((3 * D : ℕ) : ℝ) + 1) / (D : ℝ))) *
              (((Q₂ - Q₁ : ℕ) : ℝ) * (C_P * (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59)) :=
            mul_le_mul hcoef hsum_bd (norm_nonneg _) (by positivity)
        _ = (6 * C_P / (D : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (Real.log ((3 * D : ℕ) : ℝ) + 1) *
              (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59 := by ring
    have hDne : (D : ℝ) ≠ 0 := by positivity
    calc ∑ d ∈ Dsupp, _
        ≤ ∑ _d ∈ Dsupp, ((6 * C_P / (D : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (Real.log ((3 * D : ℕ) : ℝ) + 1) *
            (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59) := Finset.sum_le_sum hper_d
      _ = (Dsupp.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (D : ℝ)) * _ := mul_le_mul_of_nonneg_right hDsupp_card (by positivity)
      _ = 18 * C_P * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (Real.log ((3 * D : ℕ) : ℝ) + 1) *
            (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59 := by field_simp [hDne]; ring
  · -- U_tail
    have hdiff : (U_tot : ℂ) - (U_MT : ℂ) - U_E1 =
        ∑ d ∈ Dsupp, ((bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 : ℝ) : ℂ) *
          (((∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => Nat.Coprime r d),
              bumpFun (((r : ℝ) - R₀) / (L : ℝ)) : ℝ) : ℂ) -
            ((((L : ℝ) / (d : ℝ)) * c₀ * (Nat.totient d : ℝ) : ℝ) : ℂ) -
            (((L : ℝ) / (d : ℝ) : ℝ) : ℂ) * ∑ h ∈ Hset,
              bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
                ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
                  eC (((h : ℝ) * (a : ℝ)) / (d : ℝ))) := by
      dsimp only [U_tot, U_MT, U_E1]; push_cast
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro d _; ring
    rw [hdiff]
    refine (norm_sum_le _ _).trans ?_
    let err_cop (d : ℕ) : ℂ :=
      ((∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => Nat.Coprime r d),
          bumpFun (((r : ℝ) - R₀) / (L : ℝ)) : ℝ) : ℂ) -
        ((((L : ℝ) / (d : ℝ)) * c₀ * (Nat.totient d : ℝ) : ℝ) : ℂ) -
        (((L : ℝ) / (d : ℝ) : ℝ) : ℂ) * ∑ h ∈ Hset,
          bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
            ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
              eC (((h : ℝ) * (a : ℝ)) / (d : ℝ))
    have hper_d : ∀ d ∈ Dsupp,
        ‖((bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 : ℝ) : ℂ) * err_cop d‖ ≤
        (6 * C_P / (D : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (Real.log ((3 * D : ℕ) : ℝ) + 1) *
          (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59 := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      by_cases hlt : d < D / 2
      · have hb0 : bumpFun ((d : ℝ) / (D : ℝ)) = 0 := by
          apply bumpFun_eq_zero_of_le
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          exact_mod_cast (show d * 2 ≤ 1 * D by omega)
        rw [hb0]; simp only [zero_mul, Complex.ofReal_zero, norm_zero]; positivity
      have hd_ge : D / 2 ≤ d := by omega
      have hphi := hphi_inv_ge d hd hd_ge
      have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (bumpFun_nonneg _) (by positivity))]
      have hcop_err := (coprime_bump_poisson_err hPois hd1 hR hH hR₀_nn hN_ge).trans
        (mul_le_mul_of_nonneg_left (hpow59_le d hd) (by positivity))
      have hcoef : bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 * (Nat.totient d : ℝ) ≤
          ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (6 * (Real.log ((3 * D : ℕ) : ℝ) + 1) / (D : ℝ)) := by
        have hsimp : ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 * (Nat.totient d : ℝ) =
            (Jp.card : ℝ) ^ 2 * ((1 : ℝ) / (Nat.totient d : ℝ)) := by field_simp [hphi_pos.ne']
        rw [mul_assoc, hsimp]
        refine (mul_le_of_le_one_left (by positivity) (bumpFun_le_one _)).trans ?_
        exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hJp_le 2) hphi (by positivity) (by positivity)
      calc bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 * ‖err_cop d‖
          ≤ (bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2) *
              (C_P * (Nat.totient d : ℝ) * (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59) :=
            mul_le_mul_of_nonneg_left hcop_err (mul_nonneg (bumpFun_nonneg _) (by positivity))
        _ = (bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 * (Nat.totient d : ℝ)) *
              (C_P * (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59) := by ring
        _ ≤ (((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (6 * (Real.log ((3 * D : ℕ) : ℝ) + 1) / (D : ℝ))) *
              (C_P * (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (6 * C_P / (D : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (Real.log ((3 * D : ℕ) : ℝ) + 1) *
              (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59 := by ring
    have hDne : (D : ℝ) ≠ 0 := by positivity
    calc ∑ d ∈ Dsupp, _
        ≤ ∑ _d ∈ Dsupp, ((6 * C_P / (D : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (Real.log ((3 * D : ℕ) : ℝ) + 1) *
            (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59) := Finset.sum_le_sum hper_d
      _ = (Dsupp.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (D : ℝ)) * _ := mul_le_mul_of_nonneg_right hDsupp_card (by positivity)
      _ = 18 * C_P * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (Real.log ((3 * D : ℕ) : ℝ) + 1) *
            (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59 := by field_simp [hDne]; ring

/-- Dyadic Range 2 discrepancy bound combining Cauchy-Schwarz dispersion reduction,
truncated Poisson summation, Barban-Davenport-Halberstam main term, Ramanujan U^{Err1},
radical-truncated V^{Err1}, smooth diagonal W^{Err1, diag}, and Vaughan off-diagonal W^{Err1, off}. -/
theorem range2_rect_dyadic_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ (R₁ R₂ Q₁ Q₂ D F₀ H U Z : ℕ) (Msw : ℝ),
      4 ≤ D → R₁ < R₂ → 2 * (R₂ - R₁) ≤ R₁ →
      Q₁ < Q₂ → Q₂ < 2 * Q₁ →
      2 ≤ F₀ → 2 * F₀ ≤ D → 4 * D < Q₁ →
      1 ≤ H → 2 ≤ U → 1 ≤ Z →
      U * U < Q₁ → 2 * H < Q₁ → 2 * Z < Q₁ → H ≤ Q₁ →
      let Kmax := 3 * (Q₂ - Q₁) / D + 1
      Kmax < Q₁ → 2 * H * Kmax < Q₁ →
      (H : ℝ) * (Kmax : ℝ) ^ 2 * (D : ℝ) ≤ (Q₁ : ℝ) ^ 3 →
      0 ≤ Msw →
      (∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
        2 ≤ f → f ≤ F₀ → χ.IsPrimitive →
        ‖∑ q ∈ (Finset.Ioc Q₁ Q₂).filter Nat.Prime, χ (q : ZMod f)‖ ≤ Msw) →
      let L := R₂ - R₁
      let R₀ : ℝ := (R₁ : ℝ) - (L : ℝ)
      (∑ d ∈ (Finset.Icc D (2 * D)).filter (fun d => Odd d ∧ Squarefree d),
        |disc (primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) d|) ^ 2 ≤
        C * (((D + 1 : ℕ) : ℝ) * (L : ℝ)) *
          (-- Main term (BDH)
           (L : ℝ) * (2 * Real.log ((4 * D : ℕ) : ℝ) + 1) ^ 2 * (Real.log ((4 * D : ℕ) : ℝ) + 1) *
             (((F₀ : ℝ) / ((D / 2 : ℕ) : ℝ)) * Msw ^ 2 +
               ((Nat.log 2 (4 * D) + 1 : ℕ) : ℝ) *
                 (4 * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 / (((D / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
                   8 * ((Q₂ - Q₁ : ℕ) : ℝ))) +
           -- Poisson tails
           ((Q₂ - Q₁ : ℕ) : ℝ) * (((Q₂ - Q₁ : ℕ) : ℝ) * (Real.log ((3 * D : ℕ) : ℝ) + 1) + (D : ℝ)) *
             (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59 +
           -- U^{Err1}
           (L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (H : ℝ) *
             (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 * ((3 * D : ℕ) : ℝ) ^ (1 / 5000 : ℝ) *
             (H : ℝ) ^ (1 / 5000 : ℝ) / ((D : ℝ) ^ 2) +
           -- V^{Err1}
           ((L : ℝ) / (D : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 *
             (((Real.log (Z : ℝ) + 1) / (D : ℝ)) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
                 (H : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3) +
              (H : ℝ) * ((Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / (Z : ℝ) +
                 ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ))) +
           -- W^{Err1, diag}
           ((L : ℝ) / (D : ℝ)) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
             (H : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3) +
           -- W^{Err1, off}
           ((L : ℝ) / (D : ℝ)) *
             (((Q₂ - Q₁ : ℕ) : ℝ) * (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) * (H : ℝ) ^ 2 / (Q₁ : ℝ) +
              (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) ^ 2 *
                (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 *
                (Q₂ : ℝ) ^ (1 / 1000 : ℝ) * (2 * Real.log (Q₂ : ℝ) + 4) ^ 4 *
                vaughanMainTerms Q₂ Q₂ D H U)) := by
  obtain ⟨C_P, hCP, hPois⟩ := poisson_ap_bump_trunc
  obtain ⟨C_S, hCS, hSmooth⟩ := smooth_d_kloosterman_ap_bound
  obtain ⟨C_V, hCV, hVerr⟩ := dispersion_V_err1_bound
  obtain ⟨C_W, hCW, hWoff⟩ := dispersion_W_off_err1_bound
  obtain ⟨C_U, hCU, hUerr⟩ := dispersion_U_err1_bound
  let C_tot : ℝ := max 6 (max (64 * C_P) (max C_U (max (2 * C_V) (max C_S C_W))))
  refine ⟨C_tot, by dsimp only [C_tot]; positivity, ?_⟩
  intro R₁ R₂ Q₁ Q₂ D F₀ H U Z Msw hD hR hL_small hQ hQ2lt hF₀ hFD hQ_gt
    hH hU hZ hU2 h2H h2Z hH_le Kmax hKmax_lt h2HK_lt hvar_Q1 hMsw0 hsw L R₀
  have hL_pos : 1 ≤ L := by dsimp only [L]; omega
  have hR₀_nn : 0 ≤ R₀ := by
    dsimp only [R₀, L]
    have : (R₂ - R₁ : ℕ) ≤ R₁ := by omega
    have : ((R₂ - R₁ : ℕ) : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast this
    linarith
  have hN_ge : R₀ + 3 * (L : ℝ) ≤ ((2 * R₂ : ℕ) : ℝ) := by
    dsimp only [R₀, L]
    have hcast : ((R₂ - R₁ : ℕ) : ℝ) = (R₂ : ℝ) - (R₁ : ℝ) := by exact_mod_cast Nat.cast_sub hR.le
    rw [hcast]; push_cast; linarith
  let Jp := (Finset.Ioc Q₁ Q₂).filter Nat.Prime
  let Dsupp := (Finset.Icc 1 (3 * D)).filter Odd
  let Hset := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
  let c₀ : ℝ := (bumpHat 0).re
  -- Step 1: Apply Cauchy-Schwarz dispersion reduction.
  have hCS_red := dispersion_cs_reduction R₁ R₂ Q₁ Q₂ D (by omega) hR hQ hL_small (by omega)
  dsimp only at hCS_red
  let W_tot : ℝ := ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) *
    ∑ q₁ ∈ Jp, ∑ _q₂ ∈ Jp.filter (fun q₂ => q₂ % d = q₁ % d),
      ∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => (r * q₁) % d = 2 % d),
        bumpFun (((r : ℝ) - R₀) / (L : ℝ))
  let V_tot : ℝ := ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) *
    ∑ q₁ ∈ Jp, ∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => (r * q₁) % d = 2 % d),
      bumpFun (((r : ℝ) - R₀) / (L : ℝ))
  let U_tot : ℝ := ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 *
    ∑ r ∈ (Finset.Icc 1 (2 * R₂)).filter (fun r => Nat.Coprime r d),
      bumpFun (((r : ℝ) - R₀) / (L : ℝ))
  let W_MT : ℝ := ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) * ((L : ℝ) / (d : ℝ)) * c₀ *
    ∑ q₁ ∈ Jp, ((Jp.filter (fun q₂ => q₂ % d = q₁ % d)).card : ℝ)
  let V_MT : ℝ := ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) *
    ((L : ℝ) / (d : ℝ)) * c₀ * (Jp.card : ℝ)
  let U_MT : ℝ := ∑ d ∈ Dsupp, bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 *
    ((L : ℝ) / (d : ℝ)) * c₀ * (Nat.totient d : ℝ)
  let W_diag_E1 : ℂ := (((L : ℝ) / (D : ℝ) : ℝ) : ℂ) *
    ∑ h ∈ Hset, ∑ q₁ ∈ Jp, ∑ d ∈ (Finset.Icc 1 (3 * D)).filter (fun d => Odd d ∧ 1 ∣ d),
      (1 : ℂ) * weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
        kloosPhase (2 * h) q₁ d
  let W_off_E1 : ℂ := (((L : ℝ) / (D : ℝ) : ℝ) : ℂ) *
    ∑ d ∈ Dsupp, ∑ q₁ ∈ Jp, ∑ _q₂ ∈ Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d),
      ∑ h ∈ Hset, weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
        kloosPhase (2 * h) q₁ d
  let V_E1 : ℂ := ∑ d ∈ Dsupp, ((bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) *
      ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
    ∑ q₁ ∈ Jp, ∑ h ∈ Hset,
      bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) * kloosPhase (2 * h) q₁ d
  let U_E1 : ℂ := ∑ d ∈ Dsupp, ((bumpFun ((d : ℝ) / (D : ℝ)) * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 *
      ((L : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
    ∑ h ∈ Hset, bumpHat ((h : ℝ) * (L : ℝ) / (d : ℝ)) * eC (-(h : ℝ) * R₀ / (d : ℝ)) *
      ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d), eC (((h : ℝ) * (a : ℝ)) / (d : ℝ))
  -- Step 2: Poisson tail bounds for W_tot, V_tot, U_tot.
  obtain ⟨hW_tail, hV_tail, hU_tail⟩ :=
    dispersion_poisson_tails_bound hCP hPois hD hR hQ_gt hH hR₀_nn hN_ge
  -- Step 3: Bound the 5 non-tail components (MT, U_E1, V_E1, W_diag_E1, W_off_E1).
  have hMT_bd := dispersion_MT_bound R₁ R₂ Q₁ Q₂ D F₀ Msw hD hR hQ hF₀ hFD hQ_gt hMsw0 hsw
  have hU_bd := hUerr R₁ R₂ Q₁ Q₂ D H R₀ hD hR hH
  -- Step 4: Combine W_tot - 2 * V_tot + U_tot via real-part inequality.
  have hreal_ineq : W_tot - 2 * V_tot + U_tot ≤
      (W_MT - 2 * V_MT + U_MT) +
      ‖(W_tot : ℂ) - (W_MT : ℂ) - W_diag_E1 - W_off_E1‖ +
      2 * ‖(V_tot : ℂ) - (V_MT : ℂ) - V_E1‖ +
      ‖(U_tot : ℂ) - (U_MT : ℂ) - U_E1‖ +
      ‖W_diag_E1‖ + ‖W_off_E1‖ + 2 * ‖V_E1‖ + ‖U_E1‖ := by
    let Z_rem : ℂ := ((W_tot : ℂ) - (W_MT : ℂ) - W_diag_E1 - W_off_E1) -
      2 * ((V_tot : ℂ) - (V_MT : ℂ) - V_E1) +
      ((U_tot : ℂ) - (U_MT : ℂ) - U_E1) +
      W_diag_E1 + W_off_E1 - 2 * V_E1 + U_E1
    have hZ_eq : ((W_tot - 2 * V_tot + U_tot - (W_MT - 2 * V_MT + U_MT) : ℝ) : ℂ) = Z_rem := by
      dsimp only [Z_rem]; push_cast; ring
    have hre : W_tot - 2 * V_tot + U_tot - (W_MT - 2 * V_MT + U_MT) ≤ ‖Z_rem‖ := by
      have h1 : (Z_rem).re = W_tot - 2 * V_tot + U_tot - (W_MT - 2 * V_MT + U_MT) := by
        rw [← hZ_eq, Complex.ofReal_re]
      rw [← h1]; exact Complex.re_le_norm Z_rem
    have hnormZ : ‖Z_rem‖ ≤
        ‖(W_tot : ℂ) - (W_MT : ℂ) - W_diag_E1 - W_off_E1‖ +
        2 * ‖(V_tot : ℂ) - (V_MT : ℂ) - V_E1‖ +
        ‖(U_tot : ℂ) - (U_MT : ℂ) - U_E1‖ +
        ‖W_diag_E1‖ + ‖W_off_E1‖ + 2 * ‖V_E1‖ + ‖U_E1‖ := by
      dsimp only [Z_rem]
      have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      have h1 := norm_add_le
        (((W_tot : ℂ) - (W_MT : ℂ) - W_diag_E1 - W_off_E1) -
          2 * ((V_tot : ℂ) - (V_MT : ℂ) - V_E1) +
          ((U_tot : ℂ) - (U_MT : ℂ) - U_E1) + W_diag_E1 + W_off_E1 - 2 * V_E1) U_E1
      have h2 := norm_sub_le
        (((W_tot : ℂ) - (W_MT : ℂ) - W_diag_E1 - W_off_E1) -
          2 * ((V_tot : ℂ) - (V_MT : ℂ) - V_E1) +
          ((U_tot : ℂ) - (U_MT : ℂ) - U_E1) + W_diag_E1 + W_off_E1) (2 * V_E1)
      have h3 := norm_add_le
        (((W_tot : ℂ) - (W_MT : ℂ) - W_diag_E1 - W_off_E1) -
          2 * ((V_tot : ℂ) - (V_MT : ℂ) - V_E1) +
          ((U_tot : ℂ) - (U_MT : ℂ) - U_E1) + W_diag_E1) W_off_E1
      have h4 := norm_add_le
        (((W_tot : ℂ) - (W_MT : ℂ) - W_diag_E1 - W_off_E1) -
          2 * ((V_tot : ℂ) - (V_MT : ℂ) - V_E1) +
          ((U_tot : ℂ) - (U_MT : ℂ) - U_E1)) W_diag_E1
      have h5 := norm_add_le
        (((W_tot : ℂ) - (W_MT : ℂ) - W_diag_E1 - W_off_E1) -
          2 * ((V_tot : ℂ) - (V_MT : ℂ) - V_E1)) ((U_tot : ℂ) - (U_MT : ℂ) - U_E1)
      have h6 := norm_sub_le ((W_tot : ℂ) - (W_MT : ℂ) - W_diag_E1 - W_off_E1)
        (2 * ((V_tot : ℂ) - (V_MT : ℂ) - V_E1))
      rw [norm_mul, hn2] at h2 h6
      linarith
    linarith
  have hWdiag_bd : ‖W_diag_E1‖ ≤ C_S * ((L : ℝ) / (D : ℝ)) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
      (H : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3) := by
    dsimp only [W_diag_E1]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hsm := hSmooth D L H 1 Q₁ Q₂ R₀ 0 hD hL_pos hH le_rfl odd_one hQ (by omega) h2H (by omega) hR₀_nn
    simp only [↓reduceIte, mul_one] at hsm
    exact (mul_le_mul_of_nonneg_left hsm (by positivity)).trans_eq (by ring)
  have hV_bd := hVerr R₁ R₂ Q₁ Q₂ D H Z R₀ hD hR hQ hR₀_nn hH hZ (by omega) h2H h2Z
  have hWoff_bd := hWoff R₁ R₂ Q₁ Q₂ D H U R₀ hD hR hQ hQ2lt hR₀_nn hH hU hU2 (by omega)
    hKmax_lt h2HK_lt hvar_Q1 hH_le
  -- Combine all 6 pieces with C_tot.
  set T_MT := (L : ℝ) * (2 * Real.log ((4 * D : ℕ) : ℝ) + 1) ^ 2 * (Real.log ((4 * D : ℕ) : ℝ) + 1) *
    (((F₀ : ℝ) / ((D / 2 : ℕ) : ℝ)) * Msw ^ 2 +
      ((Nat.log 2 (4 * D) + 1 : ℕ) : ℝ) *
        (4 * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 / (((D / 2 : ℕ) : ℝ) * (F₀ : ℝ)) + 8 * ((Q₂ - Q₁ : ℕ) : ℝ)))
  set T_tail := ((Q₂ - Q₁ : ℕ) : ℝ) * (((Q₂ - Q₁ : ℕ) : ℝ) * (Real.log ((3 * D : ℕ) : ℝ) + 1) + (D : ℝ)) *
    (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59
  set T_U := (L : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (H : ℝ) *
    (Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 * ((3 * D : ℕ) : ℝ) ^ (1 / 5000 : ℝ) *
    (H : ℝ) ^ (1 / 5000 : ℝ) / ((D : ℝ) ^ 2)
  set T_V := ((L : ℝ) / (D : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 *
    (((Real.log (Z : ℝ) + 1) / (D : ℝ)) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
        (H : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3) +
     (H : ℝ) * ((Real.log ((3 * D : ℕ) : ℝ) + 1) ^ 2 / (Z : ℝ) +
        ((3 * D : ℕ) : ℝ) ^ (1 / 2500 : ℝ) / Real.sqrt (Z : ℝ)))
  set T_Wd := ((L : ℝ) / (D : ℝ)) * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) *
    (H : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt (Q₂ : ℝ) * (Real.log (Q₂ : ℝ) + 3)
  set T_Wo := ((L : ℝ) / (D : ℝ)) *
    (((Q₂ - Q₁ : ℕ) : ℝ) * (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) * (H : ℝ) ^ 2 / (Q₁ : ℝ) +
     (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) ^ 2 *
       (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 *
       (Q₂ : ℝ) ^ (1 / 1000 : ℝ) * (2 * Real.log (Q₂ : ℝ) + 4) ^ 4 *
       vaughanMainTerms Q₂ Q₂ D H U)
  have hlog4D : 0 ≤ Real.log ((4 * D : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4 * D by omega))
  have hlog3D : 0 ≤ Real.log ((3 * D : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * D by omega))
  have hlogQ2 : 0 ≤ Real.log (Q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q₂ by omega))
  have hlogZ : 0 ≤ Real.log (Z : ℝ) := Real.log_nonneg (by exact_mod_cast hZ)
  have hvm_nn := vaughanMainTerms_nonneg Q₂ Q₂ D H U
  have hTMT_nn : 0 ≤ T_MT := by dsimp only [T_MT]; positivity
  have hTtail_nn : 0 ≤ T_tail := by dsimp only [T_tail]; positivity
  have hTU_nn : 0 ≤ T_U := by dsimp only [T_U]; positivity
  have hTV_nn : 0 ≤ T_V := by dsimp only [T_V]; positivity
  have hTWd_nn : 0 ≤ T_Wd := by dsimp only [T_Wd]; positivity
  have hTWo_nn : 0 ≤ T_Wo := by dsimp only [T_Wo]; positivity
  have htail_comb :
      ‖(W_tot : ℂ) - (W_MT : ℂ) - W_diag_E1 - W_off_E1‖ +
      2 * ‖(V_tot : ℂ) - (V_MT : ℂ) - V_E1‖ +
      ‖(U_tot : ℂ) - (U_MT : ℂ) - U_E1‖ ≤ (64 * C_P) * T_tail := by
    set P59 : ℝ := (((3 * D : ℕ) : ℝ) / ((H : ℝ) * (L : ℝ))) ^ 59
    have hP59_nn : 0 ≤ P59 := by dsimp only [P59]; positivity
    have h1 : 9 * C_P * ((Q₂ - Q₁ : ℕ) : ℝ) * (((Q₂ - Q₁ : ℕ) : ℝ) + (D : ℝ)) * P59 ≤
        (9 * C_P) * T_tail := by
      have hlog1 : (1 : ℝ) ≤ Real.log ((3 * D : ℕ) : ℝ) + 1 := by linarith
      have hmid : ((Q₂ - Q₁ : ℕ) : ℝ) + (D : ℝ) ≤
          ((Q₂ - Q₁ : ℕ) : ℝ) * (Real.log ((3 * D : ℕ) : ℝ) + 1) + (D : ℝ) := by
        exact add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) hlog1) le_rfl
      dsimp only [T_tail]
      calc 9 * C_P * ((Q₂ - Q₁ : ℕ) : ℝ) * (((Q₂ - Q₁ : ℕ) : ℝ) + (D : ℝ)) * P59
          ≤ 9 * C_P * ((Q₂ - Q₁ : ℕ) : ℝ) *
              (((Q₂ - Q₁ : ℕ) : ℝ) * (Real.log ((3 * D : ℕ) : ℝ) + 1) + (D : ℝ)) * P59 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid (by positivity)) hP59_nn
        _ = (9 * C_P) * (((Q₂ - Q₁ : ℕ) : ℝ) *
              (((Q₂ - Q₁ : ℕ) : ℝ) * (Real.log ((3 * D : ℕ) : ℝ) + 1) + (D : ℝ)) * P59) := by ring
    have h2 : 18 * C_P * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (Real.log ((3 * D : ℕ) : ℝ) + 1) * P59 ≤
        (18 * C_P) * T_tail := by
      dsimp only [T_tail]
      have hmid : ((Q₂ - Q₁ : ℕ) : ℝ) * (Real.log ((3 * D : ℕ) : ℝ) + 1) ≤
          ((Q₂ - Q₁ : ℕ) : ℝ) * (Real.log ((3 * D : ℕ) : ℝ) + 1) + (D : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) D]
      calc 18 * C_P * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 * (Real.log ((3 * D : ℕ) : ℝ) + 1) * P59
          = 18 * C_P * ((Q₂ - Q₁ : ℕ) : ℝ) *
              (((Q₂ - Q₁ : ℕ) : ℝ) * (Real.log ((3 * D : ℕ) : ℝ) + 1)) * P59 := by ring
        _ ≤ 18 * C_P * ((Q₂ - Q₁ : ℕ) : ℝ) *
              (((Q₂ - Q₁ : ℕ) : ℝ) * (Real.log ((3 * D : ℕ) : ℝ) + 1) + (D : ℝ)) * P59 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid (by positivity)) hP59_nn
        _ = (18 * C_P) * (((Q₂ - Q₁ : ℕ) : ℝ) *
              (((Q₂ - Q₁ : ℕ) : ℝ) * (Real.log ((3 * D : ℕ) : ℝ) + 1) + (D : ℝ)) * P59) := by ring
    have hCP_nn : 0 ≤ C_P * T_tail := by positivity
    linarith [hW_tail, hV_tail, hU_tail, h1, h2]
  have htot_comb : W_tot - 2 * V_tot + U_tot ≤ C_tot * (T_MT + T_tail + T_U + T_V + T_Wd + T_Wo) := by
    have c1 : (6 : ℝ) ≤ C_tot := le_max_left _ _
    have c2 : 64 * C_P ≤ C_tot := (le_max_left _ _).trans (le_max_right _ _)
    have c3 : C_U ≤ C_tot := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have c4 : 2 * C_V ≤ C_tot :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have c5 : C_S ≤ C_tot :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    have c6 : C_W ≤ C_tot :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    have b1 : W_MT - 2 * V_MT + U_MT ≤ C_tot * T_MT :=
      (hMT_bd.trans_eq (by dsimp only [T_MT]; ring)).trans (mul_le_mul_of_nonneg_right c1 hTMT_nn)
    have b2 : ‖(W_tot : ℂ) - (W_MT : ℂ) - W_diag_E1 - W_off_E1‖ +
        2 * ‖(V_tot : ℂ) - (V_MT : ℂ) - V_E1‖ + ‖(U_tot : ℂ) - (U_MT : ℂ) - U_E1‖ ≤ C_tot * T_tail :=
      htail_comb.trans (mul_le_mul_of_nonneg_right c2 hTtail_nn)
    have b3 : ‖U_E1‖ ≤ C_tot * T_U :=
      (hU_bd.trans_eq (by dsimp only [T_U]; ring)).trans (mul_le_mul_of_nonneg_right c3 hTU_nn)
    have b4 : 2 * ‖V_E1‖ ≤ C_tot * T_V :=
      ((mul_le_mul_of_nonneg_left hV_bd (by norm_num)).trans_eq (by dsimp only [T_V]; ring)).trans
        (mul_le_mul_of_nonneg_right c4 hTV_nn)
    have b5 : ‖W_diag_E1‖ ≤ C_tot * T_Wd :=
      (hWdiag_bd.trans_eq (by dsimp only [T_Wd]; ring)).trans (mul_le_mul_of_nonneg_right c5 hTWd_nn)
    have b6 : ‖W_off_E1‖ ≤ C_tot * T_Wo :=
      (hWoff_bd.trans_eq (by dsimp only [T_Wo]; ring)).trans (mul_le_mul_of_nonneg_right c6 hTWo_nn)
    linarith
  calc (∑ d ∈ (Finset.Icc D (2 * D)).filter (fun d => Odd d ∧ Squarefree d),
          |disc (primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) d|) ^ 2
      ≤ (((D + 1 : ℕ) : ℝ) * (L : ℝ)) * (W_tot - 2 * V_tot + U_tot) := hCS_red
    _ ≤ (((D + 1 : ℕ) : ℝ) * (L : ℝ)) * (C_tot * (T_MT + T_tail + T_U + T_V + T_Wd + T_Wo)) :=
        mul_le_mul_of_nonneg_left htot_comb (by positivity)
    _ = C_tot * (((D + 1 : ℕ) : ℝ) * (L : ℝ)) * (T_MT + T_tail + T_U + T_V + T_Wd + T_Wo) := by ring

end SwitchSqrt
