import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiDispS2Core

/-!
Layer 2C (Part 4B — `BfiDispS2`):
Complete pure elementary Weil-bound proof of `stage1S2Bfi_sub_M3_bound`
(`‖stage1S2Bfi - stage1M3Bfi‖ ≤ (1 / 16) * (M₁ K₁² / D₁) * X^(-ε/40)`) for 2-fold BFI `4/7 - ε`:
- Exact `m`-Poisson expansion `stage1S2Bfi_inner_m_poisson_diff` (`M_2 = M_3` identically via
  `moebius_inv_sum_coprime_eq_totient_ratio` + `totient_mul_mul_gcd_eq`, zero reciprocity!),
- Separation of `r₁` from `h` via `mellinSepS_eq_fourier_inv`,
- Smooth Cauchy–Schwarz over `k₁` (`dispPhi(k₁ / K₁)`) + `smooth_incomplete_kloosterman_bound`
  + `s2_j0_per_t_bound`, closing ALL `n ∈ [1/3, 1/2]` in one unified proof (margins `-ε/20`, `-1/4`, `-1/56`)!
-/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap Classical

noncomputable section

private theorem continuous_finset_sum_s2 {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integrable_finset_sum_s2 {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero]
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_s2 {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ x : ℝ, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hrew, Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_s2 s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-! ### 1. Exact `m`-Poisson expansion for `S_2 - M_3` (ZERO reciprocity!) -/

/-- Exact `m`-Poisson difference for a single `(d, r₁, r₂, k₁)` inner sum of `stage1S2Bfi - stage1M3Bfi`. -/
theorem stage1S2Bfi_inner_m_poisson_diff {a : ℤ} {M₁ d r₁ r₂ k₁ : ℕ}
    (hM₁ : 1 ≤ M₁) (hd : 1 ≤ d) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hk₁ : 1 ≤ k₁)
    (hdr₁_a : (d * r₁).Coprime a.natAbs) (hk₁_cop : k₁.Coprime (d * r₁)) :
    (∑ m ∈ Finset.Icc 1 (3 * M₁),
      if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime m r₂ then
        dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) -
    (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
      ((Nat.totient (d * r₁ * r₂) : ℂ) / ((d : ℂ) * (r₁ : ℂ) * (r₂ : ℂ) * (Nat.totient (d * r₁) : ℂ))) =
    ∑ e ∈ r₂.divisors.filter (fun e => e.Coprime (d * r₁)),
      ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
        (((((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) : ℝ) : ℂ) *
          ∑' h : ℤ, if h ≠ 0 then
            𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) *
            s2InvPhaseBfi (d * r₁) (e * k₁) (a * h)
          else 0) := by
  set V := d * r₁
  have hV_pos : 1 ≤ V := Nat.mul_pos hd hr₁
  haveI : NeZero V := ⟨by omega⟩
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by positivity
  have hR : ⌈3 * (M₁ : ℝ)⌉₊ ≤ 3 * M₁ := by
    have hcast : 3 * (M₁ : ℝ) = ((3 * M₁ : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Nat.ceil_natCast]
  -- Expand `Nat.Coprime m r₂` via Möbius inversion; terms with `¬ e.Coprime V` drop because `m.Coprime V`.
  have hS_eq : (∑ m ∈ Finset.Icc 1 (3 * M₁),
      if ((V : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime m r₂ then
        dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) =
      ∑ e ∈ r₂.divisors.filter (fun e => e.Coprime V),
        ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
          ∑ m ∈ (Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => ((V : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ e ∣ m),
            dispPhiS ((m : ℝ) / (M₁ : ℝ)) := by
    have hstep1 : ∀ m ∈ Finset.Icc 1 (3 * M₁),
        (if ((V : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime m r₂ then
          dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) =
        ∑ e ∈ r₂.divisors.filter (fun e => e.Coprime V),
          if ((V : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ e ∣ m then
            ((ArithmeticFunction.moebius e : ℤ) : ℂ) * dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0 := by
      intro m _
      by_cases hmV : ((V : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a))
      · have hm_cop_V : m.Coprime V := (coprime_of_dvd_sub_int hdr₁_a hmV).2
        have hLHS : (if ((V : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime m r₂ then
            dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) =
            (if m.Coprime r₂ then (1 : ℂ) else 0) * dispPhiS ((m : ℝ) / (M₁ : ℝ)) := by
          by_cases hc : m.Coprime r₂
          · rw [ite_eq_left ⟨hmV, hc⟩, ite_eq_left hc, one_mul]
          · rw [ite_eq_right (fun h => hc h.2), ite_eq_right hc, zero_mul]
        rw [hLHS, coprime_eq_sum_moebius_dvd m r₂ hr₂, Finset.sum_mul]
        symm; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases heV : e.Coprime V
        · rw [ite_eq_left heV]
          by_cases hem : e ∣ m
          · rw [ite_eq_left ⟨hmV, hem⟩, ite_eq_left hem]
          · rw [ite_eq_right (fun h => hem h.2), ite_eq_right hem, zero_mul]
        · rw [ite_eq_right heV]
          have hnot : ¬ e ∣ m := fun hem => heV (hm_cop_V.coprime_dvd_left hem)
          rw [ite_eq_right hnot, zero_mul]
      · rw [ite_eq_right (fun h => hmV h.1)]
        symm; refine Finset.sum_eq_zero fun e _ => ite_eq_right (fun h => hmV h.1)
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
  have hM_eq : (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
      ((Nat.totient (V * r₂) : ℂ) / ((d : ℂ) * (r₁ : ℂ) * (r₂ : ℂ) * (Nat.totient V : ℂ))) =
      ∑ e ∈ r₂.divisors.filter (fun e => e.Coprime V),
        ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
          (((((M₁ : ℝ) / ((V * e : ℕ) : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0) := by
    have hmoeb := moebius_inv_sum_coprime_eq_totient_ratio hV_pos hr₂
    have hrew : (∑ e ∈ r₂.divisors.filter (fun e => e.Coprime V),
        ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
          (((((M₁ : ℝ) / ((V * e : ℕ) : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0)) =
        ((M₁ : ℂ) / (V : ℂ)) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
          ∑ e ∈ r₂.divisors.filter (fun e => e.Coprime V),
            ((ArithmeticFunction.moebius e : ℤ) : ℂ) / (e : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by push_cast; ring
    rw [hrew, hmoeb]; dsimp only [V]; push_cast; ring
  rw [hS_eq, hM_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨hedvd, heV⟩ := Finset.mem_filter.mp he
  have he_pos : 1 ≤ e := Nat.pos_of_mem_divisors hedvd
  have hek_cop : (e * k₁).Coprime V := heV.mul_left hk₁_cop
  rw [← mul_sub]; congr 1
  -- Explicit CRT root `b_e = e * a * u` where `u = (e * k₁)⁻¹ mod V`!
  let u : ℕ := (↑(ZMod.unitOfCoprime (e * k₁) hek_cop)⁻¹ : ZMod V).val
  have hu_inv : ((e * k₁ : ℕ) : ZMod V) * (u : ZMod V) = 1 := by
    dsimp only [u]; rw [ZMod.natCast_zmod_val]
    change (ZMod.unitOfCoprime (e * k₁) hek_cop : ZMod V) *
      (↑(ZMod.unitOfCoprime (e * k₁) hek_cop)⁻¹ : ZMod V) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  let b_e : ℤ := (e : ℤ) * (a * (u : ℤ))
  have hfilt : (Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => ((V : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ e ∣ m) =
      (Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (m : ℤ) ≡ b_e [ZMOD ((V * e : ℕ) : ℤ)]) := by
    ext m; simp only [Finset.mem_filter]; refine and_congr_right fun _ => ?_
    have hV_be : (V : ℤ) ∣ b_e * (k₁ : ℤ) - a := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      dsimp only [b_e]; push_cast
      calc (e : ZMod V) * ((a : ZMod V) * (u : ZMod V)) * (k₁ : ZMod V) - (a : ZMod V)
          = (a : ZMod V) * (((e * k₁ : ℕ) : ZMod V) * (u : ZMod V)) - (a : ZMod V) := by push_cast; ring
        _ = (a : ZMod V) * 1 - (a : ZMod V) := by rw [hu_inv]
        _ = 0 := by ring
    have he_be : (e : ℤ) ∣ b_e := dvd_mul_right (e : ℤ) _
    rw [Int.modEq_iff_dvd]
    constructor
    · rintro ⟨hmV, hem⟩
      have h1 : (V : ℤ) ∣ b_e - (m : ℤ) := by
        have hmul : (V : ℤ) ∣ (b_e - (m : ℤ)) * (k₁ : ℤ) := by
          have heq : (b_e - (m : ℤ)) * (k₁ : ℤ) = (b_e * (k₁ : ℤ) - a) - (((m * k₁ : ℕ) : ℤ) - a) := by
            push_cast; ring
          rw [heq]; exact dvd_sub hV_be hmV
        exact hk₁_cop.symm.isCoprime.dvd_of_dvd_mul_right hmul
      have h2 : (e : ℤ) ∣ b_e - (m : ℤ) := dvd_sub he_be (Int.natCast_dvd_natCast.mpr hem)
      push_cast; exact heV.symm.isCoprime.mul_dvd h1 h2
    · intro hVe; push_cast at hVe
      have h1 : (V : ℤ) ∣ b_e - (m : ℤ) := dvd_trans (dvd_mul_right (V : ℤ) (e : ℤ)) hVe
      have h2 : (e : ℤ) ∣ b_e - (m : ℤ) := dvd_trans (dvd_mul_left (e : ℤ) (V : ℤ)) hVe
      refine ⟨?_, ?_⟩
      · have heq : ((m * k₁ : ℕ) : ℤ) - a = (b_e * (k₁ : ℤ) - a) - (b_e - (m : ℤ)) * (k₁ : ℤ) := by
          push_cast; ring
        rw [heq]; exact dvd_sub hV_be (dvd_mul_of_dvd_left h1 _)
      · have hm_e : (e : ℤ) ∣ (m : ℤ) := by
          have heq : (m : ℤ) = b_e - (b_e - (m : ℤ)) := by ring
          rw [heq]; exact dvd_sub he_be h2
        exact Int.natCast_dvd_natCast.mp hm_e
  rw [hfilt, poisson_Icc_modEq dispPhiS (fun x hx => dispPhiS_eq_zero_of_not_mem hx) hM₁_pos (Nat.mul_pos hV_pos he_pos) hR b_e]
  have hVe_pos : (0 : ℝ) < ((V * e : ℕ) : ℝ) := by positivity
  have hsumm : Summable (fun h : ℤ => 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((V * e : ℕ) : ℝ)) *
      crossCuspExp (((b_e * h : ℤ) : ℝ) / ((V * e : ℕ) : ℝ))) := by
    have h1 := (summable_schwartz_fourier_scaled dispPhiS (div_pos hVe_pos hM₁_pos)).norm.mul_left (((V * e : ℕ) : ℝ) / (M₁ : ℝ))
    refine Summable.of_norm_bounded h1 fun h => ?_
    rw [norm_mul, crossCuspExp_norm, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (div_pos hVe_pos hM₁_pos)), ← mul_assoc,
      mul_inv_cancel₀ (div_pos hVe_pos hM₁_pos).ne', one_mul, div_div_eq_mul_div]
  have hphase' : ∀ h : ℤ, crossCuspExp (((b_e * h : ℤ) : ℝ) / ((V * e : ℕ) : ℝ)) = s2InvPhaseBfi V (e * k₁) (a * h) := by
    intro h
    rw [s2InvPhaseBfi_eq_of_coprime _ hek_cop]
    have harg : (((b_e * h : ℤ) : ℝ) / ((V * e : ℕ) : ℝ)) = (((a * h * (u : ℤ) : ℤ) : ℝ) / (V : ℝ)) := by
      dsimp only [b_e]; push_cast
      have heR : (e : ℝ) ≠ 0 := by positivity
      have hVR : (V : ℝ) ≠ 0 := by positivity
      field_simp [heR, hVR]
    rw [harg, ← stdAddChar_intCast_eq_e V (a * h * (u : ℤ))]
    congr 1; push_cast; dsimp only [u]; rw [ZMod.natCast_zmod_val]
  have hsplit : (∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((V * e : ℕ) : ℝ)) *
        crossCuspExp (((b_e * h : ℤ) : ℝ) / ((V * e : ℕ) : ℝ))) =
      𝓕 (dispPhiS : ℝ → ℂ) 0 +
      ∑' h : ℤ, if h ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((V * e : ℕ) : ℝ)) *
        s2InvPhaseBfi V (e * k₁) (a * h) else 0 := by
    have hs0 : Summable (fun h : ℤ => if h = 0 then 𝓕 (dispPhiS : ℝ → ℂ) 0 else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun h hh => by simp [show h ≠ 0 by simpa using hh]
    have hsnz : Summable (fun h : ℤ => if h ≠ 0 then
        𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((V * e : ℕ) : ℝ)) * s2InvPhaseBfi V (e * k₁) (a * h) else 0) :=
      Summable.of_norm_bounded hsumm.norm fun h => by
        by_cases hh : h ≠ 0
        · rw [ite_eq_left hh, ← hphase' h]
        · rw [ite_eq_right hh, norm_zero]; exact norm_nonneg _
    calc _ = ∑' h : ℤ, ((if h = 0 then 𝓕 (dispPhiS : ℝ → ℂ) 0 else 0) +
          (if h ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((V * e : ℕ) : ℝ)) *
            s2InvPhaseBfi V (e * k₁) (a * h) else 0)) := tsum_congr fun h => by
          by_cases hh : h = 0
          · subst hh; simp [crossCuspExp]
          · rw [ite_eq_right hh, ite_eq_left hh, zero_add, hphase' h]
      _ = _ := by rw [hs0.tsum_add hsnz, tsum_ite_eq]
  rw [hsplit, mul_add, add_sub_cancel_left]

/-- Factorized `r₂, k₂`-coefficient `A(d, e, k₁)` in `stage1S2Bfi - stage1M3Bfi`. -/
def s2CoeffA (d e : ℕ) (Rset : Finset ℕ) (γr : ℕ → ℝ) (K₁ K₂ : ℕ) (β : ℕ → ℂ) (k₁ : ℕ) : ℂ :=
  ∑ r₂ ∈ Rset.filter (fun r => e ∣ r),
    (γr r₂ : ℂ) * ((Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ)) *
      ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => k.Coprime (d * r₂) ∧ k₁ % d = k % d),
        starRingEnd ℂ (β k₂)

/-- Exact factorization of `stage1S2Bfi - stage1M3Bfi` as a double sum over `(d, e)`! -/
theorem stage1S2Bfi_sub_M3_eq_sum_de {a : ℤ} {M₁ K₁ K₂ D₁ D₂ R₁ R₂ : ℕ}
    (hM₁ : 1 ≤ M₁) (hK₁ : 1 ≤ K₁) (hD₁ : 1 ≤ D₁) (hR₁ : 1 ≤ R₁)
    (β : ℕ → ℂ) (γr : ℕ → ℝ) :
    let Dset := (Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs)
    let Rset := (Finset.Icc R₁ R₂).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs)
    stage1S2Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β =
      ∑ d ∈ Dset, ∑ e ∈ (Finset.Icc 1 R₂).filter (fun e => e.Coprime d),
        ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
          ∑ k₁ ∈ Finset.Icc K₁ K₂, (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) *
            ∑ r₁ ∈ Rset.filter (fun r => r.Coprime e),
              ((γr r₁ : ℂ) * ((((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) : ℝ) : ℂ)) *
                ∑' h : ℤ, if h ≠ 0 then
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) *
                  s2InvPhaseBfi (d * r₁) (e * k₁) (a * h)
                else 0 := by
  intro Dset Rset
  -- Step 1: Rewrite `stage1S2Bfi - stage1M3Bfi` term-by-term over `(d, r₁, r₂, k₁, k₂)`.
  have hdiff1 : stage1S2Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β =
      ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
        ((γr r₁ * γr r₂ : ℝ) : ℂ) * ((Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ)) *
        ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => k.Coprime (d * r₁)),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => k.Coprime (d * r₂) ∧ k₁ % d = k % d),
            β k₁ * starRingEnd ℂ (β k₂) *
              ((∑ m ∈ Finset.Icc 1 (3 * M₁),
                  if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime m r₂ then
                    dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) -
               (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                ((Nat.totient (d * r₁ * r₂) : ℂ) / ((d : ℂ) * (r₁ : ℂ) * (r₂ : ℂ) * (Nat.totient (d * r₁) : ℂ)))) := by
    unfold stage1S2Bfi stage1M3Bfi
    have hM3_push : ((M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
        ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          ((γr r₁ * γr r₂ * ((Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
            ((Nat.totient d : ℂ) / (Nat.totient (d * Nat.gcd r₁ r₂) : ℂ)) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
              if k₁ % d = k₂ % d then β k₁ * starRingEnd ℂ (β k₂) else 0) =
        ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          ((M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0) *
            (((γr r₁ * γr r₂ * ((Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
            ((Nat.totient d : ℂ) / (Nat.totient (d * Nat.gcd r₁ r₂) : ℂ)) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
              if k₁ % d = k₂ % d then β k₁ * starRingEnd ℂ (β k₂) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁ _ => Finset.mul_sum _ _ _
    rw [hM3_push]; simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hda : d.Coprime a.natAbs := (Finset.mem_filter.mp hd).2.2
    have hd1 : 1 ≤ d := hD₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    refine Finset.sum_congr rfl fun r₁ hr₁ => Finset.sum_congr rfl fun r₂ hr₂ => ?_
    have hr₁_a : r₁.Coprime a.natAbs := (Finset.mem_filter.mp hr₁).2.2
    have hdr₁_a : (d * r₁).Coprime a.natAbs := hda.mul_left hr₁_a
    have hr₁_pos : 1 ≤ r₁ := hR₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).1).1
    have hr₂_pos : 1 ≤ r₂ := hR₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).1).1
    have hpref : (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
        ((((γr r₁ * γr r₂ * ((Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
          ((Nat.totient d : ℂ) / (Nat.totient (d * Nat.gcd r₁ r₂) : ℂ)))) =
        (((γr r₁ * γr r₂ : ℝ) : ℂ) * ((Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ))) *
        ((M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
          ((Nat.totient (d * r₁ * r₂) : ℂ) / ((d : ℂ) * (r₁ : ℂ) * (r₂ : ℂ) * (Nat.totient (d * r₁) : ℂ)))) := by
      have htot := totient_mul_mul_gcd_eq d r₁ r₂
      have htotC : (Nat.totient (d * r₁ * r₂) : ℂ) * (Nat.totient (d * Nat.gcd r₁ r₂) : ℂ) =
          (Nat.gcd r₁ r₂ : ℂ) * (Nat.totient (d * r₁) : ℂ) * (Nat.totient (d * r₂) : ℂ) := by exact_mod_cast htot
      have hpdr1 : (Nat.totient (d * r₁) : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos hd1 hr₁_pos)).ne'
      have hpdr2 : (Nat.totient (d * r₂) : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos hd1 hr₂_pos)).ne'
      have hpdg : (Nat.totient (d * Nat.gcd r₁ r₂) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos hd1 (Nat.gcd_pos_of_pos_left r₂ hr₁_pos))).ne'
      have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have hr1C : (r₁ : ℂ) ≠ 0 := by exact_mod_cast (by omega : r₁ ≠ 0)
      have hr2C : (r₂ : ℂ) ≠ 0 := by exact_mod_cast (by omega : r₂ ≠ 0)
      push_cast; field_simp [hpdr1, hpdr2, hpdg, hdC, hr1C, hr2C]
      linear_combination (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 * (γr r₁ : ℂ) * (γr r₂ : ℂ) * (Nat.totient d : ℂ) * htotC.symm
    have hS2_filt : (∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂,
        β k₁ * starRingEnd ℂ (β k₂) *
          ∑ m ∈ Finset.Icc 1 (3 * M₁),
            if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
               ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
              dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) =
        ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => k.Coprime (d * r₁)),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => k.Coprime (d * r₂) ∧ k₁ % d = k % d),
            β k₁ * starRingEnd ℂ (β k₂) *
              ∑ m ∈ Finset.Icc 1 (3 * M₁),
                if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime m r₂ then
                  dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      by_cases hk1 : k₁.Coprime (d * r₁)
      · rw [ite_eq_left hk1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        by_cases hk2 : k₂.Coprime (d * r₂) ∧ k₁ % d = k₂ % d
        · rw [ite_eq_left hk2]; congr 1
          refine Finset.sum_congr rfl fun m _ => ?_
          have hkr2 : k₂.Coprime r₂ := hk2.1.coprime_dvd_right (dvd_mul_left r₂ d)
          have hiff : ((((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
              ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂) ↔
              ((((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime m r₂) := by
            constructor
            · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3.coprime_dvd_left (dvd_mul_right m k₂)⟩
            · rintro ⟨h1, h3⟩
              have hd1' : (d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a) :=
                dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right d r₁)) h1
              have hd2' : (d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a) := by
                rw [dvd_sub_iff_modEqZ] at hd1' ⊢
                exact (Int.natCast_modEq_iff.mpr (Nat.ModEq.mul_left m hk2.2.symm)).trans hd1'
              exact ⟨h1, hd2', h3.mul_left hkr2⟩
          by_cases h : (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime m r₂
          · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
          · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
        · rw [ite_eq_right hk2]
          suffices h0 : (∑ m ∈ Finset.Icc 1 (3 * M₁),
              if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                 ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
                dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) = 0 by rw [h0, mul_zero]
          refine Finset.sum_eq_zero fun m _ => ite_eq_right fun ⟨hm1, hm2, hmr2⟩ => hk2 ?_
          have hkd2 : k₂.Coprime d := (coprime_of_dvd_sub_int hda hm2).1
          have hmd : m.Coprime d := (coprime_of_dvd_sub_int hdr₁_a hm1).2.coprime_dvd_right (dvd_mul_right d r₁)
          have hkr2 : k₂.Coprime r₂ := hmr2.coprime_dvd_left (dvd_mul_left k₂ m)
          have hm1d : (d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a) :=
            dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right d r₁)) hm1
          have hmZ : ((m * k₁ : ℕ) : ℤ) ≡ ((m * k₂ : ℕ) : ℤ) [ZMOD d] :=
            (dvd_sub_iff_modEqZ.mp hm1d).trans (dvd_sub_iff_modEqZ.mp hm2).symm
          exact ⟨hkd2.mul_right hkr2, Nat.ModEq.cancel_left_of_coprime hmd.symm (Int.natCast_modEq_iff.mp hmZ)⟩
      · rw [ite_eq_right hk1]
        refine Finset.sum_eq_zero fun k₂ _ => ?_
        suffices h0 : (∑ m ∈ Finset.Icc 1 (3 * M₁),
            if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
               ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
              dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) = 0 by rw [h0, mul_zero]
        refine Finset.sum_eq_zero fun m _ => ite_eq_right fun ⟨hm1, _, _⟩ => hk1 (coprime_of_dvd_sub_int hdr₁_a hm1).1
    have hM3_filt : (∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
        ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
          if k₁ % d = k₂ % d then β k₁ * starRingEnd ℂ (β k₂) else 0) =
        ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂) ∧ k₁ % d = k % d),
            β k₁ * starRingEnd ℂ (β k₂) :=
      Finset.sum_congr rfl fun k₁ _ => by rw [← Finset.sum_filter, Finset.filter_filter]
    rw [hS2_filt, hM3_filt, ← mul_assoc ((M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0), hpref,
      mul_assoc _ ((M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 * _), ← mul_sub]
    congr 1; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k₂ _ => by ring
  rw [hdiff1]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hda : d.Coprime a.natAbs := (Finset.mem_filter.mp hd).2.2
  have hd1 : 1 ≤ d := hD₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  -- Apply `stage1S2Bfi_inner_m_poisson_diff` and swap `e` outside!
  let F : ℕ → ℕ → ℕ → ℂ := fun e k₁ r₁ =>
    ((γr r₁ : ℂ) * ((((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) : ℝ) : ℂ)) *
      ∑' h : ℤ, if h ≠ 0 then
        𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) *
        s2InvPhaseBfi (d * r₁) (e * k₁) (a * h)
      else 0
  have hstep_LHS :
      (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
        ((γr r₁ * γr r₂ : ℝ) : ℂ) * ((Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ)) *
        ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => k.Coprime (d * r₁)),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => k.Coprime (d * r₂) ∧ k₁ % d = k % d),
            β k₁ * starRingEnd ℂ (β k₂) *
              ((∑ m ∈ Finset.Icc 1 (3 * M₁),
                  if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime m r₂ then
                    dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) -
               (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                ((Nat.totient (d * r₁ * r₂) : ℂ) / ((d : ℂ) * (r₁ : ℂ) * (r₂ : ℂ) * (Nat.totient (d * r₁) : ℂ))))) =
      ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ∑ k₁ ∈ Finset.Icc K₁ K₂,
        ∑ e ∈ (Finset.Icc 1 R₂).filter (fun e => e.Coprime d),
          if e ∣ r₂ ∧ r₁.Coprime e then
            ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
              (β k₁ * ((γr r₂ : ℂ) * ((Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ)) *
                ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => k.Coprime (d * r₂) ∧ k₁ % d = k % d),
                  starRingEnd ℂ (β k₂))) * F e k₁ r₁
          else 0 := by
    refine Finset.sum_congr rfl fun r₁ hr₁ => Finset.sum_congr rfl fun r₂ hr₂ => ?_
    have hr₁_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).1
    have hr₂_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).1
    have hr₁_pos : 1 ≤ r₁ := hR₁.trans hr₁_I.1
    have hr₂_pos : 1 ≤ r₂ := hR₁.trans hr₂_I.1
    have hdr₁_a : (d * r₁).Coprime a.natAbs := hda.mul_left (Finset.mem_filter.mp hr₁).2.2
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
    have hk₁_pos : 1 ≤ k₁ := hK₁.trans (Finset.mem_Icc.mp hk₁).1
    by_cases hk1c : k₁.Coprime (d * r₁)
    · rw [ite_eq_left hk1c]
      have hsub_e : r₂.divisors.filter (fun e => e.Coprime (d * r₁)) =
          ((Finset.Icc 1 R₂).filter (fun e => e.Coprime d)).filter (fun e => e ∣ r₂ ∧ r₁.Coprime e) := by
        ext e; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc, Nat.coprime_mul_iff_right]
        constructor
        · rintro ⟨⟨hdvd, _⟩, hcd, hcr⟩
          exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hdvd hr₂_pos, (Nat.le_of_dvd hr₂_pos hdvd).trans hr₂_I.2⟩, hcd⟩, hdvd, hcr.symm⟩
        · rintro ⟨⟨_, hcd⟩, hdvd, hrc⟩
          exact ⟨⟨hdvd, by omega⟩, hcd, hrc.symm⟩
      have hpois := stage1S2Bfi_inner_m_poisson_diff hM₁ hd1 hr₁_pos hr₂_pos hk₁_pos hdr₁_a hk1c
      simp_rw [hpois, hsub_e, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hcond : e ∣ r₂ ∧ r₁.Coprime e
      · rw [ite_eq_left hcond, ite_eq_left hcond]
        conv_rhs => rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        dsimp only [F]; push_cast; ring
      · rw [ite_eq_right hcond, ite_eq_right hcond]
    · rw [ite_eq_right hk1c]; symm
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with hcond
      · have hF0 : F e k₁ r₁ = 0 := by
          dsimp only [F]
          have hnot_ek : ¬ (e * k₁).Coprime (d * r₁) := fun h => hk1c (Nat.coprime_mul_iff_left.mp h).2
          have h0 : ∀ h : ℤ, (if h ≠ 0 then
              𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) *
              s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) else 0) = 0 := fun h => by
            by_cases hh : h ≠ 0
            · rw [ite_eq_left hh, s2InvPhaseBfi_eq_zero_of_not_coprime _ hnot_ek, mul_zero]
            · exact ite_eq_right hh
          simp_rw [h0, tsum_zero, mul_zero]
        rw [hF0, mul_zero]
      · rfl
  rw [hstep_LHS]
  -- Swap `e` to the outside, then `k₁`, then factor `r₂` (`s2CoeffA`) and `r₁`!
  have hswap_e : ∀ (G : ℕ → ℕ → ℕ → ℕ → ℂ),
      (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ e ∈ (Finset.Icc 1 R₂).filter (fun e => e.Coprime d), G r₁ r₂ k₁ e) =
      ∑ e ∈ (Finset.Icc 1 R₂).filter (fun e => e.Coprime d), ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ r₂ ∈ Rset, ∑ r₁ ∈ Rset, G r₁ r₂ k₁ e := by
    intro G
    have s1 : ∀ r₁ r₂, (∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ e ∈ (Finset.Icc 1 R₂).filter (fun e => e.Coprime d), G r₁ r₂ k₁ e) =
        ∑ e ∈ (Finset.Icc 1 R₂).filter (fun e => e.Coprime d), ∑ k₁ ∈ Finset.Icc K₁ K₂, G r₁ r₂ k₁ e := fun _ _ => Finset.sum_comm
    have s2 : ∀ r₁, (∑ r₂ ∈ Rset, ∑ e ∈ (Finset.Icc 1 R₂).filter (fun e => e.Coprime d), ∑ k₁ ∈ Finset.Icc K₁ K₂, G r₁ r₂ k₁ e) =
        ∑ e ∈ (Finset.Icc 1 R₂).filter (fun e => e.Coprime d), ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ r₂ ∈ Rset, G r₁ r₂ k₁ e := fun r₁ => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    simp_rw [s1, s2]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap_e]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  unfold s2CoeffA
  conv_rhs => rw [Finset.mul_sum (s := Rset.filter (fun r => e ∣ r)), Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  by_cases her₂ : e ∣ r₂
  · rw [ite_eq_left her₂]
    conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    by_cases hrc : r₁.Coprime e
    · rw [ite_eq_left ⟨her₂, hrc⟩, ite_eq_left hrc]; dsimp only [F]; ring
    · rw [ite_eq_right (fun h => hrc h.2), ite_eq_right hrc]
  · rw [ite_eq_right her₂]
    refine Finset.sum_eq_zero fun r₁ _ => ite_eq_right (fun h => her₂ h.1)

/-! ### 2. Fixed `(d, e)` Mellin–Cauchy–Weil bound (`s2_de_fixed_bound`) -/

set_option maxHeartbeats 1200000 in
/-- Core bound for a fixed `(d, e)` pair in `stage1S2Bfi - stage1M3Bfi`:
separates `r₁` from `h` via `mellinSepS_eq_fourier_inv`, applies smooth Cauchy–Schwarz in `k₁`,
and closes via `smooth_incomplete_kloosterman_bound` + `s2_j0_per_t_bound`! -/
theorem s2_de_bulk_bound {a : ℤ} {X M₁ K₁ K₂ D₁ D₂ R₁ R₂ d e H : ℕ}
    {η Cdiv C₂ C_sep : ℝ}
    (ha : a ≠ 0) (hX1 : (1 : ℝ) ≤ (X : ℝ)) (hη : 0 < η) (hCdiv_pos : 0 < Cdiv)
    (hDiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cdiv * (n : ℝ) ^ η)
    (hC₂_pos : 0 < C₂) (hC₂ : ∀ ξ : ℝ, ‖𝓕 (dispPhiS : ℝ → ℂ) ξ‖ ≤ C₂ / (1 + |ξ|) ^ 2)
    (hCsep_pos : 0 < C_sep) (hCsep : ∀ y ξ : ℝ, ‖𝓕 (mellinSepS y : ℝ → ℂ) ξ‖ ≤ C_sep / (1 + ξ ^ 2))
    (hM₁ : 1 ≤ M₁) (hK₁ : 1 ≤ K₁) (hK : K₁ ≤ K₂) (hK₂ : K₂ ≤ 2 * K₁)
    (hD₁ : 1 ≤ D₁) (hd_lo : D₁ ≤ d) (hd_hi : d ≤ D₂) (hD₂ : D₂ ≤ 2 * D₁)
    (hR₁ : 1 ≤ R₁) (hR : R₁ ≤ R₂) (hR₂ : R₂ ≤ 2 * R₁) (hR₂X : (R₂ : ℝ) ≤ 2 * (X : ℝ))
    (hDR_X : ((D₂ * R₂ ^ 2 : ℕ) : ℝ) ≤ 8 * (X : ℝ) ^ (2 : ℕ))
    (he1 : 1 ≤ e) (he_d : e.Coprime d) (hH : 1 ≤ H)
    {Dset Rset : Finset ℕ} (hRsub : Rset ⊆ Finset.Icc R₁ R₂)
    {β : ℕ → ℂ} {γr : ℕ → ℝ} {B_A : ℝ} (hBA_nn : 0 ≤ B_A)
    (hβA : ∀ k₁ ∈ Finset.Icc K₁ K₂, ‖β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁‖ ≤ B_A)
    (hγr : ∀ r, |γr r| ≤ 1) :
    let Hset := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
    ‖∑ k₁ ∈ Finset.Icc K₁ K₂, (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) *
        ∑ r₁ ∈ Rset.filter (fun r => r.Coprime e),
          ((γr r₁ : ℂ) * ((((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) : ℝ) : ℂ)) *
            ∑ h ∈ Hset,
              𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) *
              s2InvPhaseBfi (d * r₁) (e * k₁) (a * h)‖ ≤
      Real.pi * C_sep * ((M₁ : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) * (e : ℝ))) * (Real.sqrt (2 * (K₁ : ℝ)) * B_A) *
        Real.sqrt (
          ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv * (8 * (X : ℝ) ^ (2 : ℕ)) ^ η *
            (16 * (1 + Real.log (2 * (X : ℝ)))) * (K₁ : ℝ) * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ)) +
          128 * C₂ * Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η) *
            (R₁ : ℝ) ^ 2 * (H : ℝ) ^ 2 * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) := by
  intro Hset
  have hd1 : 1 ≤ d := hD₁.trans hd_lo
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by positivity
  have hR₁_pos : (0 : ℝ) < (R₁ : ℝ) := by positivity
  have he_pos : (0 : ℝ) < (e : ℝ) := by positivity
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := by positivity
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith only [hX1]
  -- Define Mellin-separated integrand `J(ξ)` for fixed `(d, e)`!
  let R_e := Rset.filter (fun r => r.Coprime e)
  let G_xi : ℝ → ℕ → ℂ := fun ξ k₁ =>
    ∑ r₁ ∈ R_e, ∑ h ∈ Hset,
      (((γr r₁ * ((R₁ : ℝ) / (r₁ : ℝ)) : ℝ) : ℂ) * crossCuspExp (ξ * Real.log ((r₁ : ℝ) / (R₁ : ℝ))) *
        𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ) *
      s2InvPhaseBfi (d * r₁) (e * k₁) (a * h)
  let J_xi : ℝ → ℂ := fun ξ =>
    ∑ k₁ ∈ Finset.Icc K₁ K₂, (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) * G_xi ξ k₁
  -- 1. Express the LHS as `(M₁ / (d * R₁ * e)) * ∫ ξ, J_xi ξ` using `mellinSepS_eq_fourier_inv`!
  have hJ_int : Integrable J_xi := by
    have hcont : Continuous J_xi := by
      refine continuous_finset_sum_s2 _ fun k₁ _ => continuous_const.mul ?_
      refine continuous_finset_sum_s2 _ fun r₁ _ => continuous_finset_sum_s2 _ fun h _ => ?_
      have hc1 : Continuous (fun ξ : ℝ => crossCuspExp (ξ * Real.log ((r₁ : ℝ) / (R₁ : ℝ)))) := by
        unfold crossCuspExp; fun_prop
      have hc2 : Continuous (fun ξ : ℝ => 𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ) := by
        have heq : (fun ξ : ℝ => 𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ) =
            (𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ))) : 𝓢(ℝ, ℂ)) := by
          funext ξ; exact (SchwartzMap.fourier_coe (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)))).symm ▸ rfl
        rw [heq]; exact (𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)))).continuous
      exact ((continuous_const.mul hc1).mul hc2).mul continuous_const
    have hdom : Integrable (fun ξ : ℝ => (((Finset.Icc K₁ K₂).card : ℝ) * B_A *
        (R_e.card : ℝ) * (Hset.card : ℝ) * C_sep) * (1 + ξ ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
    calc ‖J_xi ξ‖
        ≤ ∑ k₁ ∈ Finset.Icc K₁ K₂, B_A * ((R_e.card : ℝ) * ((Hset.card : ℝ) * (C_sep / (1 + ξ ^ 2)))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ => ?_)
          rw [norm_mul]
          refine mul_le_mul (hβA k₁ hk₁) ?_ (norm_nonneg _) hBA_nn
          calc ‖G_xi ξ k₁‖
              ≤ ∑ r₁ ∈ R_e, ∑ _h ∈ Hset, (C_sep / (1 + ξ ^ 2)) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ hr₁ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
                have hr₁_ge : (R₁ : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hRsub (Finset.mem_filter.mp hr₁).1)).1
                have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := lt_of_lt_of_le hR₁_pos hr₁_ge
                rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
                  abs_of_nonneg (div_nonneg hR₁_pos.le hr₁_pos.le), crossCuspExp_norm, mul_one]
                have h1 : |γr r₁| * ((R₁ : ℝ) / (r₁ : ℝ)) ≤ 1 :=
                  (mul_le_mul (hγr r₁) ((div_le_one hr₁_pos).mpr hr₁_ge) (div_nonneg hR₁_pos.le hr₁_pos.le) zero_le_one).trans_eq (one_mul 1)
                exact (mul_le_mul ((mul_le_mul h1 (hCsep _ ξ) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
                  (norm_s2InvPhaseBfi_le_one _ _ _) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
            _ = (R_e.card : ℝ) * ((Hset.card : ℝ) * (C_sep / (1 + ξ ^ 2))) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ = (((Finset.Icc K₁ K₂).card : ℝ) * B_A * (R_e.card : ℝ) * (Hset.card : ℝ) * C_sep) * (1 + ξ ^ 2)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]; ring
  have hLHS_int :
      (∑ k₁ ∈ Finset.Icc K₁ K₂, (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) *
        ∑ r₁ ∈ R_e,
          ((γr r₁ : ℂ) * ((((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) : ℝ) : ℂ)) *
            ∑ h ∈ Hset,
              𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) *
              s2InvPhaseBfi (d * r₁) (e * k₁) (a * h)) =
      ((((M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ) : ℂ) * ∫ ξ : ℝ, J_xi ξ := by
    have hterm_int : ∀ k₁ ∈ Finset.Icc K₁ K₂, ∀ r₁ ∈ R_e, ∀ h ∈ Hset,
        Integrable (fun ξ : ℝ =>
          (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) *
            ((((γr r₁ * ((R₁ : ℝ) / (r₁ : ℝ)) : ℝ) : ℂ) * crossCuspExp (ξ * Real.log ((r₁ : ℝ) / (R₁ : ℝ))) *
              𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ) *
            s2InvPhaseBfi (d * r₁) (e * k₁) (a * h))) := by
      intro k₁ hk₁ r₁ hr₁ h _
      have hc1 : Continuous (fun ξ : ℝ => crossCuspExp (ξ * Real.log ((r₁ : ℝ) / (R₁ : ℝ)))) := by
        unfold crossCuspExp; fun_prop
      have hc2 : Continuous (fun ξ : ℝ => 𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ) := by
        have heq : (fun ξ : ℝ => 𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ) =
            (𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ))) : 𝓢(ℝ, ℂ)) := by
          funext ξ; exact (SchwartzMap.fourier_coe (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)))).symm ▸ rfl
        rw [heq]; exact (𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)))).continuous
      have hcont : Continuous (fun ξ : ℝ =>
          (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) *
            ((((γr r₁ * ((R₁ : ℝ) / (r₁ : ℝ)) : ℝ) : ℂ) * crossCuspExp (ξ * Real.log ((r₁ : ℝ) / (R₁ : ℝ))) *
              𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ) *
            s2InvPhaseBfi (d * r₁) (e * k₁) (a * h))) :=
        continuous_const.mul (((continuous_const.mul hc1).mul hc2).mul continuous_const)
      refine (integrable_inv_one_add_sq.const_mul (B_A * C_sep)).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => ?_)
      have hr₁_ge : (R₁ : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hRsub (Finset.mem_filter.mp hr₁).1)).1
      have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := lt_of_lt_of_le hR₁_pos hr₁_ge
      rw [norm_mul]
      have hinner : ‖(((γr r₁ * ((R₁ : ℝ) / (r₁ : ℝ)) : ℝ) : ℂ) * crossCuspExp (ξ * Real.log ((r₁ : ℝ) / (R₁ : ℝ))) *
            𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ) *
            s2InvPhaseBfi (d * r₁) (e * k₁) (a * h)‖ ≤ C_sep / (1 + ξ ^ 2) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (div_nonneg hR₁_pos.le hr₁_pos.le), crossCuspExp_norm, mul_one]
        have h1 : |γr r₁| * ((R₁ : ℝ) / (r₁ : ℝ)) ≤ 1 :=
          (mul_le_mul (hγr r₁) ((div_le_one hr₁_pos).mpr hr₁_ge) (div_nonneg hR₁_pos.le hr₁_pos.le) zero_le_one).trans_eq (one_mul 1)
        have h2 := (mul_le_mul h1 (hCsep ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) ξ)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact (mul_le_mul h2 (norm_s2InvPhaseBfi_le_one _ _ _) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
      exact (mul_le_mul (hβA k₁ hk₁) hinner (norm_nonneg _) hBA_nn).trans_eq (by rw [div_eq_mul_inv]; ring)
    have hint_J : (∫ ξ : ℝ, J_xi ξ) = ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ r₁ ∈ R_e, ∑ h ∈ Hset,
        ∫ ξ : ℝ, (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) *
          ((((γr r₁ * ((R₁ : ℝ) / (r₁ : ℝ)) : ℝ) : ℂ) * crossCuspExp (ξ * Real.log ((r₁ : ℝ) / (R₁ : ℝ))) *
            𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ) *
          s2InvPhaseBfi (d * r₁) (e * k₁) (a * h)) := by
      have hJ_rew : J_xi = fun ξ => ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ r₁ ∈ R_e, ∑ h ∈ Hset,
          (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) *
            ((((γr r₁ * ((R₁ : ℝ) / (r₁ : ℝ)) : ℝ) : ℂ) * crossCuspExp (ξ * Real.log ((r₁ : ℝ) / (R₁ : ℝ))) *
              𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ) *
            s2InvPhaseBfi (d * r₁) (e * k₁) (a * h)) := by
        funext ξ; dsimp only [J_xi, G_xi]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁ _ => Finset.mul_sum _ _ _
      rw [hJ_rew, integral_finset_sum_s2 _ fun k₁ hk₁ => integrable_finset_sum_s2 _ fun r₁ hr₁ =>
        integrable_finset_sum_s2 _ fun h hh => hterm_int k₁ hk₁ r₁ hr₁ h hh]
      refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
      rw [integral_finset_sum_s2 _ fun r₁ hr₁ => integrable_finset_sum_s2 _ fun h hh => hterm_int k₁ hk₁ r₁ hr₁ h hh]
      refine Finset.sum_congr rfl fun r₁ hr₁ =>
        integral_finset_sum_s2 _ fun h hh => hterm_int k₁ hk₁ r₁ hr₁ h hh
    rw [hint_J, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
    have hr₁_I := Finset.mem_Icc.mp (hRsub (Finset.mem_filter.mp hr₁).1)
    have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := by exact_mod_cast (hR₁.trans hr₁_I.1)
    have hrat_mem : (r₁ : ℝ) / (R₁ : ℝ) ∈ Set.Icc (1 : ℝ) 16 := by
      refine ⟨(one_le_div hR₁_pos).mpr (by exact_mod_cast hr₁_I.1), (div_le_iff₀ hR₁_pos).mpr ?_⟩
      have : (r₁ : ℝ) ≤ 2 * (R₁ : ℝ) := by exact_mod_cast (hr₁_I.2.trans hR₂)
      linarith only [this, hR₁_pos]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hpull : (∫ ξ : ℝ, (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) *
          ((((γr r₁ * ((R₁ : ℝ) / (r₁ : ℝ)) : ℝ) : ℂ) * crossCuspExp (ξ * Real.log ((r₁ : ℝ) / (R₁ : ℝ))) *
            𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ) *
          s2InvPhaseBfi (d * r₁) (e * k₁) (a * h))) =
        (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) * ((γr r₁ * ((R₁ : ℝ) / (r₁ : ℝ)) : ℝ) : ℂ) *
          s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) *
          ∫ ξ : ℝ, 𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ *
            crossCuspExp (ξ * Real.log ((r₁ : ℝ) / (R₁ : ℝ))) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
    rw [hpull, ← mellinSepS_eq_fourier_inv _ hrat_mem]
    have harg_eq : ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) / ((r₁ : ℝ) / (R₁ : ℝ)) =
        (h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ) := by
      push_cast; field_simp [hd_pos.ne', hR₁_pos.ne', hr₁_pos.ne', he_pos.ne']
    have hfac_eq : (((M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ) : ℝ) : ℂ) * (((R₁ : ℝ) / (r₁ : ℝ) : ℝ) : ℂ) =
        (((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ) : ℝ) : ℂ) := by
      have hR : ((M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) * ((R₁ : ℝ) / (r₁ : ℝ)) =
          (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ) := by
        push_cast; field_simp [hd_pos.ne', hR₁_pos.ne', hr₁_pos.ne', he_pos.ne']
      exact_mod_cast hR
    have hpull_real : (((γr r₁ * ((R₁ : ℝ) / (r₁ : ℝ)) : ℝ) : ℂ)) = (γr r₁ : ℂ) * (((R₁ : ℝ) / (r₁ : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [harg_eq, ← hfac_eq, hpull_real]; ring
  -- 2. Pointwise Cauchy–Schwarz + smooth incomplete Kloosterman Weil bound at each `ξ : ℝ`!
  set B_sq : ℝ :=
    ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv * (8 * (X : ℝ) ^ (2 : ℕ)) ^ η *
      (16 * (1 + Real.log (2 * (X : ℝ)))) * (K₁ : ℝ) * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ)) +
    128 * C₂ * Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η) *
      (R₁ : ℝ) ^ 2 * (H : ℝ) ^ 2 * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)
  have hJ_pt : ∀ ξ : ℝ, ‖J_xi ξ‖ ≤ (C_sep / (1 + ξ ^ 2)) * (Real.sqrt (2 * (K₁ : ℝ)) * B_A) * Real.sqrt B_sq := by
    intro ξ
    have hcs1 : ‖J_xi ξ‖ ^ 2 ≤ (2 * (K₁ : ℝ) * B_A ^ 2) *
        ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) * ‖G_xi ξ k₁‖ ^ 2 := by
      have htri : ‖J_xi ξ‖ ≤ ∑ k₁ ∈ Finset.Icc K₁ K₂, ‖β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁‖ * ‖G_xi ξ k₁‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => by rw [norm_mul])
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc K₁ K₂)
        (fun k₁ => ‖β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁‖) (fun k₁ => ‖G_xi ξ k₁‖)
      have hL2A : ∑ k₁ ∈ Finset.Icc K₁ K₂, ‖β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁‖ ^ 2 ≤ 2 * (K₁ : ℝ) * B_A ^ 2 := by
        calc _ ≤ ∑ _k₁ ∈ Finset.Icc K₁ K₂, B_A ^ 2 :=
              Finset.sum_le_sum fun k₁ hk₁ => pow_le_pow_left₀ (norm_nonneg _) (hβA k₁ hk₁) 2
          _ = ((Finset.Icc K₁ K₂).card : ℝ) * B_A ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (K₁ : ℝ)) * B_A ^ 2 := mul_le_mul_of_nonneg_right
              (by exact_mod_cast (show (Finset.Icc K₁ K₂).card ≤ 2 * K₁ by rw [Nat.card_Icc]; omega)) (sq_nonneg _)
      have hG_sm : ∑ k₁ ∈ Finset.Icc K₁ K₂, ‖G_xi ξ k₁‖ ^ 2 ≤
          ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) * ‖G_xi ξ k₁‖ ^ 2 := by
        have hsub : Finset.Icc K₁ K₂ ⊆ Finset.Icc 1 (3 * K₁) := fun k hk => by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have h1 : ∑ k₁ ∈ Finset.Icc K₁ K₂, ‖G_xi ξ k₁‖ ^ 2 =
            ∑ k₁ ∈ Finset.Icc K₁ K₂, dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) * ‖G_xi ξ k₁‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
          obtain ⟨h1', h2'⟩ := Finset.mem_Icc.mp hk₁
          have hmem : (k₁ : ℝ) / (K₁ : ℝ) ∈ Set.Icc (1 : ℝ) 2 :=
            ⟨(le_div_iff₀ hK₁_pos).mpr (by simpa using (Nat.cast_le (α := ℝ)).mpr h1'),
             (div_le_iff₀ hK₁_pos).mpr (by exact_mod_cast (h2'.trans hK₂))⟩
          rw [dispPhi_eq_one hmem, one_mul]
        rw [h1]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (dispPhi_nonneg _) (sq_nonneg _)
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
        (hcs.trans (mul_le_mul hL2A hG_sm (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
    -- Expand `∑_{k₁} dispPhi(k₁ / K₁) * ‖G_xi ξ k₁‖²` and apply `smooth_incomplete_kloosterman_bound`!
    have hG_sq : ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) * ‖G_xi ξ k₁‖ ^ 2 ≤
        (C_sep / (1 + ξ ^ 2)) ^ 2 * B_sq := by
      let c_rh : ℕ → ℤ → ℂ := fun r₁ h =>
        ((γr r₁ * ((R₁ : ℝ) / (r₁ : ℝ)) : ℝ) : ℂ) * crossCuspExp (ξ * Real.log ((r₁ : ℝ) / (R₁ : ℝ))) *
          𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ
      have hc_bd : ∀ r₁ ∈ R_e, ∀ h ∈ Hset, ‖c_rh r₁ h‖ ≤ C_sep / (1 + ξ ^ 2) := by
        intro r₁ hr₁ h _
        have hr₁_ge : (R₁ : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hRsub (Finset.mem_filter.mp hr₁).1)).1
        have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := lt_of_lt_of_le hR₁_pos hr₁_ge
        dsimp only [c_rh]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (div_nonneg hR₁_pos.le hr₁_pos.le), crossCuspExp_norm, mul_one]
        have h1 : |γr r₁| * ((R₁ : ℝ) / (r₁ : ℝ)) ≤ 1 :=
          (mul_le_mul (hγr r₁) ((div_le_one hr₁_pos).mpr hr₁_ge) (div_nonneg hR₁_pos.le hr₁_pos.le) zero_le_one).trans_eq (one_mul 1)
        exact (mul_le_mul h1 (hCsep _ ξ) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hexpC : (((∑ k₁ ∈ Finset.Icc 1 (3 * K₁), dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) * ‖G_xi ξ k₁‖ ^ 2 : ℝ) : ℂ)) =
          ∑ r₁ ∈ R_e, ∑ r₁' ∈ R_e, ∑ h ∈ Hset, ∑ h' ∈ Hset,
            (c_rh r₁ h * starRingEnd ℂ (c_rh r₁' h')) *
              ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)) *
                (s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) * starRingEnd ℂ (s2InvPhaseBfi (d * r₁') (e * k₁) (a * h'))) := by
        push_cast
        have hstep : ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), (dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) : ℂ) * ((‖G_xi ξ k₁‖ : ℂ) ^ 2) =
            ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ r₁ ∈ R_e, ∑ r₁' ∈ R_e, ∑ h ∈ Hset, ∑ h' ∈ Hset,
              (c_rh r₁ h * starRingEnd ℂ (c_rh r₁' h')) *
                (dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)) *
                  (s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) * starRingEnd ℂ (s2InvPhaseBfi (d * r₁') (e * k₁) (a * h')))) := by
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          have hnorm : ((‖G_xi ξ k₁‖ : ℂ) ^ 2) = G_xi ξ k₁ * starRingEnd ℂ (G_xi ξ k₁) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
          rw [hnorm, ← dispPhiS_apply]
          have hG_eq : G_xi ξ k₁ = ∑ r₁ ∈ R_e, ∑ h ∈ Hset, c_rh r₁ h * s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) := rfl
          rw [hG_eq]; simp only [map_sum, map_mul]
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.mul_sum (s := R_e), Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₁' _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun h' _ => by ring
        rw [hstep]
        have hsw5 : ∀ (F : ℕ → ℕ → ℤ → ℤ → ℕ → ℂ),
            (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ r₁ ∈ R_e, ∑ r₁' ∈ R_e, ∑ h ∈ Hset, ∑ h' ∈ Hset, F r₁ r₁' h h' k₁) =
            ∑ r₁ ∈ R_e, ∑ r₁' ∈ R_e, ∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), F r₁ r₁' h h' k₁ := by
          intro F
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₁' _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h _ => Finset.sum_comm
        rw [hsw5]
        refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₁' _ =>
          Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => (Finset.mul_sum _ _ _).symm
      have hreal_norm : ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) * ‖G_xi ξ k₁‖ ^ 2 =
          ‖(((∑ k₁ ∈ Finset.Icc 1 (3 * K₁), dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) * ‖G_xi ξ k₁‖ ^ 2 : ℝ) : ℂ))‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (dispPhi_nonneg _) (sq_nonneg _))]
      rw [hreal_norm, hexpC]
      -- Apply triangle inequality + `smooth_incomplete_kloosterman_bound` for each `(r₁, r₁', h, h')`!
      have hpair_bd : ∀ r₁ ∈ R_e, ∀ r₁' ∈ R_e,
          (∑ h ∈ Hset, ∑ h' ∈ Hset,
            ‖∑ k₁ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)) *
              (s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) * starRingEnd ℂ (s2InvPhaseBfi (d * r₁') (e * k₁) (a * h')))‖) ≤
          ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * (Cdiv * (8 * (X : ℝ) ^ (2 : ℕ)) ^ η) * (K₁ : ℝ) *
            (4 * ((Nat.gcd r₁ r₁' : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ))) +
          32 * C₂ * (Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η)) * (H : ℝ) ^ 2 * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2) := by
        intro r₁ hr₁ r₁' hr₁'
        have hr₁_I := Finset.mem_Icc.mp (hRsub (Finset.mem_filter.mp hr₁).1)
        have hr₁'_I := Finset.mem_Icc.mp (hRsub (Finset.mem_filter.mp hr₁').1)
        have hr₁_pos : 1 ≤ r₁ := hR₁.trans hr₁_I.1
        have hr₁'_pos : 1 ≤ r₁' := hR₁.trans hr₁'_I.1
        have he₁ : e.Coprime (d * r₁) := he_d.mul_right (Finset.mem_filter.mp hr₁).2.symm
        have he₂ : e.Coprime (d * r₁') := he_d.mul_right (Finset.mem_filter.mp hr₁').2.symm
        set g := Nat.gcd r₁ r₁'
        set u₁ := r₁ / g
        set u₂ := r₁' / g
        set L := d * g * u₁ * u₂
        have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left r₁' hr₁_pos
        have hu₁_pos : 1 ≤ u₁ := Nat.div_pos (Nat.le_of_dvd hr₁_pos (Nat.gcd_dvd_left r₁ r₁')) hg_pos
        have hu₂_pos : 1 ≤ u₂ := Nat.div_pos (Nat.le_of_dvd hr₁'_pos (Nat.gcd_dvd_right r₁ r₁')) hg_pos
        have hu_cop : u₁.Coprime u₂ := Nat.coprime_div_gcd_div_gcd hg_pos
        have hL_pos : 1 ≤ L := by dsimp only [L]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd1 hg_pos) hu₁_pos) hu₂_pos
        have : NeZero L := ⟨by omega⟩
        have heL : e.Coprime L := by
          have h1 : e.Coprime u₂ := (he₂.coprime_dvd_right (dvd_mul_left r₁' d)).coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right r₁ r₁'))
          have h2 : d * g * u₁ = d * r₁ := by rw [mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ r₁')]
          dsimp only [L]; rw [h2]; exact he₁.mul_right h1
        set u_e : ℕ := (↑(ZMod.unitOfCoprime e heL)⁻¹ : ZMod L).val
        have hu_e_cop : u_e.Coprime L := by
          rw [← ZMod.isUnit_iff_coprime]; dsimp only [u_e]; rw [ZMod.natCast_zmod_val]; exact Units.isUnit _
        have hL_le_DR2 : L ≤ D₂ * R₂ ^ 2 := by
          have h1 : g * u₁ = r₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ r₁')
          have h2 : u₂ ≤ r₁' := Nat.div_le_self r₁' g
          calc L = d * (g * u₁) * u₂ := by dsimp only [L]; ring
            _ = d * r₁ * u₂ := by rw [h1]
            _ ≤ D₂ * R₂ * R₂ := Nat.mul_le_mul (Nat.mul_le_mul hd_hi hr₁_I.2) (h2.trans hr₁'_I.2)
            _ = D₂ * R₂ ^ 2 := by ring
        have hL_le_8X2 : (L : ℝ) ≤ 8 * (X : ℝ) ^ (2 : ℕ) :=
          (by exact_mod_cast hL_le_DR2 : (L : ℝ) ≤ ((D₂ * R₂ ^ 2 : ℕ) : ℝ)).trans hDR_X
        have hτL : (L.divisors.card : ℝ) ≤ Cdiv * (8 * (X : ℝ) ^ (2 : ℕ)) ^ η :=
          (hDiv L hL_pos).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg L) hL_le_8X2 hη.le) hCdiv_pos.le)
        have hL_le_8DR : (L : ℝ) ≤ 8 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2) := by
          have h1 : L ≤ (2 * D₁) * (2 * R₁) ^ 2 := hL_le_DR2.trans (Nat.mul_le_mul hD₂ (Nat.pow_le_pow_left hR₂ 2))
          have h1R : (L : ℝ) ≤ ((2 * D₁ : ℕ) : ℝ) * ((2 * R₁ : ℕ) : ℝ) ^ 2 := by exact_mod_cast h1
          push_cast at h1R; linarith only [h1R, show (2 * (D₁ : ℝ)) * (2 * (R₁ : ℝ)) ^ 2 = 8 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2) by ring]
        have hsqrtL : Real.sqrt (L : ℝ) ≤ 4 * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2) := by
          calc Real.sqrt (L : ℝ) ≤ Real.sqrt (8 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) := Real.sqrt_le_sqrt hL_le_8DR
            _ = Real.sqrt 8 * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2) := Real.sqrt_mul (by norm_num) _
            _ ≤ 4 * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2) := by
                have h8 : Real.sqrt 8 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
                gcongr
        have hper_hh : ∀ h ∈ Hset, ∀ h' ∈ Hset,
            ‖∑ k₁ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)) *
              (s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) * starRingEnd ℂ (s2InvPhaseBfi (d * r₁') (e * k₁) (a * h')))‖ ≤
            ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (K₁ : ℝ) *
              (∑ t ∈ L.divisors, if ((t : ℤ) ∣ a * (u_e : ℤ) * (h * (u₂ : ℤ) - h' * (u₁ : ℤ))) then (t : ℝ) / (L : ℝ) else 0) +
            8 * C₂ * (Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η)) * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2) := by
          intro h _ h' _
          set N : ℤ := a * (u_e : ℤ) * (h * (u₂ : ℤ) - h' * (u₁ : ℤ))
          have hrew : (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)) *
              (s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) * starRingEnd ℂ (s2InvPhaseBfi (d * r₁') (e * k₁) (a * h')))) =
              ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)) * s2InvPhaseBfi L k₁ N :=
            Finset.sum_congr rfl fun k₁ _ => by rw [s2InvPhaseBfi_mul_conj_eq_mod_L hd1 hr₁_pos hr₁'_pos he₁ he₂]
          rw [hrew]
          refine (smooth_incomplete_kloosterman_bound hC₂_pos hC₂ hK₁ hL_pos N).trans (add_le_add ?_ ?_)
          · calc ((K₁ : ℝ) / (L : ℝ)) * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * ‖kloostermanSum L 0 (N : ZMod L)‖
                ≤ ((K₁ : ℝ) / (L : ℝ)) * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ *
                    (∑ t ∈ L.divisors, if ((t : ℤ) ∣ N) then (t : ℝ) else 0) :=
                  mul_le_mul_of_nonneg_left (norm_kloostermanSum_zero_le_sum_divisors L N) (by positivity)
              _ = ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (K₁ : ℝ) *
                    (∑ t ∈ L.divisors, if ((t : ℤ) ∣ N) then (t : ℝ) / (L : ℝ) else 0) := by
                  rw [show ((K₁ : ℝ) / (L : ℝ)) * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ =
                    (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (K₁ : ℝ)) * (1 / (L : ℝ)) by ring, mul_assoc, Finset.mul_sum]
                  congr 1; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
          · have hsqτ : (L.divisors.card : ℝ) ^ 2 ≤ Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η) := by
              calc (L.divisors.card : ℝ) ^ 2 ≤ (Cdiv * (8 * (X : ℝ) ^ (2 : ℕ)) ^ η) ^ 2 :=
                    pow_le_pow_left₀ (Nat.cast_nonneg _) hτL 2
                _ = Cdiv ^ 2 * ((8 * (X : ℝ) ^ (2 : ℕ)) ^ η) ^ 2 := mul_pow _ _ 2
                _ = Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η) := by
                    rw [← Real.rpow_natCast ((8 * (X : ℝ) ^ (2 : ℕ)) ^ η) 2, ← Real.rpow_mul (by positivity)]
                    congr 2; push_cast; ring
            calc 2 * C₂ * (L.divisors.card : ℝ) ^ 2 * Real.sqrt (L : ℝ)
                ≤ 2 * C₂ * (Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η)) * (4 * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hsqτ (by positivity)) hsqrtL (Real.sqrt_nonneg _) (by positivity)
              _ = _ := by ring
        have hHcard : (Hset.card : ℝ) ≤ 2 * (H : ℝ) := by
          have hsub : Hset ⊆ (Finset.Icc 1 H).image (fun m : ℕ => (m : ℤ)) ∪
              (Finset.Icc 1 H).image (fun m : ℕ => -(m : ℤ)) := by
            intro h hh
            obtain ⟨hI, hne⟩ := Finset.mem_filter.mp hh
            obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
            by_cases hpos : 0 < h
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨h.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
            · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨h.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          have hc : Hset.card ≤ 2 * H := by
            calc Hset.card ≤ ((Finset.Icc 1 H).image (fun m : ℕ => (m : ℤ)) ∪
                  (Finset.Icc 1 H).image (fun m : ℕ => -(m : ℤ))).card := Finset.card_le_card hsub
              _ ≤ ((Finset.Icc 1 H).image _).card + ((Finset.Icc 1 H).image _).card := Finset.card_union_le _ _
              _ ≤ (Finset.Icc 1 H).card + (Finset.Icc 1 H).card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
              _ = 2 * H := by rw [Nat.card_Icc, Nat.add_sub_cancel]; omega
          exact_mod_cast hc
        -- Sum `hper_hh` over `h, h' ∈ Hset`, swap `t ∈ L.divisors` outside, and apply `s2_j0_per_t_bound`!
        have hsum_j0 : (∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ t ∈ L.divisors,
              if ((t : ℤ) ∣ a * (u_e : ℤ) * (h * (u₂ : ℤ) - h' * (u₁ : ℤ))) then (t : ℝ) / (L : ℝ) else 0) ≤
            (Cdiv * (8 * (X : ℝ) ^ (2 : ℕ)) ^ η) * (a.natAbs : ℝ) *
              (4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ))) := by
          have hsw : (∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ t ∈ L.divisors,
              if ((t : ℤ) ∣ a * (u_e : ℤ) * (h * (u₂ : ℤ) - h' * (u₁ : ℤ))) then (t : ℝ) / (L : ℝ) else 0) =
              ∑ t ∈ L.divisors, ∑ h ∈ Hset, ∑ h' ∈ Hset,
                if ((t : ℤ) ∣ a * (u_e : ℤ) * (h * (u₂ : ℤ) - h' * (u₁ : ℤ))) then (t : ℝ) / (L : ℝ) else 0 := by
            simp_rw [Finset.sum_comm (s := Hset) (t := L.divisors)]
          rw [hsw]
          have hL_eq : (1 : ℝ) / (L : ℝ) ≤ ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) / (D₁ : ℝ) := by
            have hL_mul : (L : ℝ) * (g : ℝ) = (d : ℝ) * ((r₁ : ℝ) * (r₁' : ℝ)) := by
              have : L * g = d * (r₁ * r₁') := by
                dsimp only [L]
                calc d * g * u₁ * u₂ * g = d * ((g * u₁) * (g * u₂)) := by ring
                  _ = d * (r₁ * r₁') := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ r₁'),
                        Nat.mul_div_cancel' (Nat.gcd_dvd_right r₁ r₁')]
              exact_mod_cast this
            have h1 : (1 : ℝ) / (L : ℝ) = ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) / (d : ℝ) := by
              field_simp [(show (L : ℝ) ≠ 0 by positivity), (show (r₁ : ℝ) ≠ 0 by positivity),
                (show (r₁' : ℝ) ≠ 0 by positivity), hd_pos.ne']
              linarith only [hL_mul]
            rw [h1]; exact div_le_div_of_nonneg_left (by positivity) hD₁_pos (by exact_mod_cast hd_lo)
          have hu1_eq : (1 : ℝ) / (u₁ : ℝ) ≤ ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * (R₂ : ℝ) := by
            have hgu1 : (g : ℝ) * (u₁ : ℝ) = (r₁ : ℝ) := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ r₁')
            have h1 : (1 : ℝ) / (u₁ : ℝ) = ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * (r₁' : ℝ) := by
              field_simp [(show (u₁ : ℝ) ≠ 0 by positivity), (show (r₁ : ℝ) ≠ 0 by positivity), (show (r₁' : ℝ) ≠ 0 by positivity)]
              linarith only [hgu1]
            rw [h1]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr₁'_I.2) (by positivity)
          have hbrack : 4 * (H : ℝ) ^ 2 / (L : ℝ) + 2 * (H : ℝ) / (u₁ : ℝ) ≤
              4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ)) := by
            have hA : 4 * (H : ℝ) ^ 2 / (L : ℝ) ≤ 4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ)) := by
              have h1 := mul_le_mul_of_nonneg_left hL_eq (by positivity : (0 : ℝ) ≤ 4 * (H : ℝ) ^ 2)
              linarith only [h1, show 4 * (H : ℝ) ^ 2 * (1 / (L : ℝ)) = 4 * (H : ℝ) ^ 2 / (L : ℝ) by ring,
                show 4 * (H : ℝ) ^ 2 * (((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) / (D₁ : ℝ)) =
                  4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ)) by ring]
            have hB : 2 * (H : ℝ) / (u₁ : ℝ) ≤ 4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((R₂ : ℝ) * (H : ℝ)) := by
              have h1 := mul_le_mul_of_nonneg_left hu1_eq (by positivity : (0 : ℝ) ≤ 2 * (H : ℝ))
              have hnn : 0 ≤ ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((R₂ : ℝ) * (H : ℝ)) := by positivity
              linarith only [h1, hnn, show 2 * (H : ℝ) * (1 / (u₁ : ℝ)) = 2 * (H : ℝ) / (u₁ : ℝ) by ring,
                show 2 * (H : ℝ) * (((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * (R₂ : ℝ)) =
                  2 * (((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((R₂ : ℝ) * (H : ℝ))) by ring,
                show 4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((R₂ : ℝ) * (H : ℝ)) =
                  4 * (((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((R₂ : ℝ) * (H : ℝ))) by ring]
            linarith only [hA, hB, show 4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ)) =
              4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ)) +
              4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((R₂ : ℝ) * (H : ℝ)) by ring]
          calc _ ≤ ∑ _t ∈ L.divisors, (a.natAbs : ℝ) * (4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ))) :=
                Finset.sum_le_sum fun t ht => (s2_j0_per_t_bound ha hd1 hg_pos hu₁_pos hu₂_pos hu_cop
                  (Nat.mem_divisors.mp ht).1 hu_e_cop).trans (mul_le_mul_of_nonneg_left hbrack (Nat.cast_nonneg _))
            _ = (L.divisors.card : ℝ) * ((a.natAbs : ℝ) * (4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ)))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (Cdiv * (8 * (X : ℝ) ^ (2 : ℕ)) ^ η) * ((a.natAbs : ℝ) * (4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ)))) :=
                mul_le_mul_of_nonneg_right hτL (by positivity)
            _ = _ := by ring
        calc ∑ h ∈ Hset, ∑ h' ∈ Hset, _
            ≤ ∑ h ∈ Hset, ∑ h' ∈ Hset,
                (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (K₁ : ℝ) *
                  (∑ t ∈ L.divisors, if ((t : ℤ) ∣ a * (u_e : ℤ) * (h * (u₂ : ℤ) - h' * (u₁ : ℤ))) then (t : ℝ) / (L : ℝ) else 0) +
                8 * C₂ * (Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η)) * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) :=
              Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun h' hh' => hper_hh h hh h' hh'
          _ = ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (K₁ : ℝ) *
                (∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ t ∈ L.divisors,
                  if ((t : ℤ) ∣ a * (u_e : ℤ) * (h * (u₂ : ℤ) - h' * (u₁ : ℤ))) then (t : ℝ) / (L : ℝ) else 0) +
              (Hset.card : ℝ) * (Hset.card : ℝ) *
                (8 * C₂ * (Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η)) * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (K₁ : ℝ) *
                ((Cdiv * (8 * (X : ℝ) ^ (2 : ℕ)) ^ η) * (a.natAbs : ℝ) *
                  (4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ)))) +
              (2 * (H : ℝ)) * (2 * (H : ℝ)) *
                (8 * C₂ * (Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η)) * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) := by
              exact add_le_add (mul_le_mul_of_nonneg_left hsum_j0 (by positivity))
                (mul_le_mul_of_nonneg_right (mul_le_mul hHcard hHcard (Nat.cast_nonneg _) (by positivity)) (by positivity))
          _ = ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * (Cdiv * (8 * (X : ℝ) ^ (2 : ℕ)) ^ η) * (K₁ : ℝ) *
                (4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ))) +
              32 * C₂ * (Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η)) * (H : ℝ) ^ 2 * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2) := by ring
      -- Sum `hpair_bd` over `r₁, r₁' ∈ R_e`!
      have hRe_sub : R_e ⊆ Finset.Icc R₁ R₂ := (Finset.filter_subset _ _).trans hRsub
      have hRe_card : (R_e.card : ℝ) ≤ 2 * (R₁ : ℝ) := by
        have : R_e.card ≤ 2 * R₁ := (Finset.card_le_card hRe_sub).trans (by rw [Nat.card_Icc]; omega)
        exact_mod_cast this
      have hsum_gcd : ∑ r₁ ∈ R_e, ∑ r₁' ∈ R_e, ((Nat.gcd r₁ r₁' : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) ≤
          4 * (1 + Real.log (2 * (X : ℝ))) :=
        (sum_gcd_div_mul_le hR₁ hR hR₂ R_e hRe_sub).trans
          (by have := Real.log_le_log (by exact_mod_cast (hR₁.trans hR)) hR₂X; linarith only [this])
      calc ‖∑ r₁ ∈ R_e, ∑ r₁' ∈ R_e, ∑ h ∈ Hset, ∑ h' ∈ Hset, _‖
          ≤ (C_sep / (1 + ξ ^ 2)) ^ 2 * ∑ r₁ ∈ R_e, ∑ r₁' ∈ R_e, ∑ h ∈ Hset, ∑ h' ∈ Hset,
              ‖∑ k₁ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)) *
                (s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) * starRingEnd ℂ (s2InvPhaseBfi (d * r₁') (e * k₁) (a * h')))‖ := by
            rw [Finset.mul_sum]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ hr₁ => ?_)
            rw [Finset.mul_sum]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁' hr₁' => ?_)
            rw [Finset.mul_sum]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => ?_)
            rw [Finset.mul_sum]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h' hh' => ?_)
            rw [norm_mul, norm_mul, RCLike.norm_conj]
            exact mul_le_mul_of_nonneg_right
              ((mul_le_mul (hc_bd r₁ hr₁ h hh) (hc_bd r₁' hr₁' h' hh') (norm_nonneg _) (by positivity)).trans_eq (sq _).symm)
              (norm_nonneg _)
        _ ≤ (C_sep / (1 + ξ ^ 2)) ^ 2 * B_sq := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (Finset.sum_le_sum fun r₁ hr₁ => Finset.sum_le_sum fun r₁' hr₁' => hpair_bd r₁ hr₁ r₁' hr₁').trans ?_
            simp_rw [Finset.sum_add_distrib]
            refine add_le_add ?_ ?_
            · have hpull : (∑ r₁ ∈ R_e, ∑ r₁' ∈ R_e,
                  ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * (Cdiv * (8 * (X : ℝ) ^ (2 : ℕ)) ^ η) * (K₁ : ℝ) *
                    (4 * ((Nat.gcd r₁ r₁' : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ)))) =
                  (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * (Cdiv * (8 * (X : ℝ) ^ (2 : ℕ)) ^ η) * (K₁ : ℝ) *
                    4 * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ))) *
                  (∑ r₁ ∈ R_e, ∑ r₁' ∈ R_e, ((Nat.gcd r₁ r₁' : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ)))) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁ _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁' _ => by ring
              rw [hpull]
              exact (mul_le_mul_of_nonneg_left hsum_gcd (by positivity)).trans_eq (by ring)
            · simp only [Finset.sum_const, nsmul_eq_mul]
              calc (R_e.card : ℝ) * ((R_e.card : ℝ) * (32 * C₂ * (Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η)) *
                      (H : ℝ) ^ 2 * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)))
                  ≤ (2 * (R₁ : ℝ)) * ((2 * (R₁ : ℝ)) * (32 * C₂ * (Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η)) *
                      (H : ℝ) ^ 2 * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2))) :=
                    mul_le_mul hRe_card (mul_le_mul_of_nonneg_right hRe_card (by positivity)) (by positivity) (by positivity)
                _ = _ := by ring
    have hsq_all : ‖J_xi ξ‖ ^ 2 ≤ ((C_sep / (1 + ξ ^ 2)) * (Real.sqrt (2 * (K₁ : ℝ)) * B_A) * Real.sqrt B_sq) ^ 2 := by
      have hBsq_nn : 0 ≤ B_sq := by
        have : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by linarith only [hX1])
        dsimp only [B_sq]; positivity
      calc ‖J_xi ξ‖ ^ 2 ≤ (2 * (K₁ : ℝ) * B_A ^ 2) * ((C_sep / (1 + ξ ^ 2)) ^ 2 * B_sq) :=
            hcs1.trans (mul_le_mul_of_nonneg_left hG_sq (by positivity))
        _ = ((C_sep / (1 + ξ ^ 2)) * (Real.sqrt (2 * (K₁ : ℝ)) * B_A) * Real.sqrt B_sq) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hBsq_nn]; ring
    exact le_of_sq_le_sq hsq_all (by positivity)
  -- 3. Integrate `hJ_pt` over `ξ ∈ ℝ` using `integral_inv_one_add_sq = π`!
  rw [hLHS_int, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hpref_le : (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ) ≤ (M₁ : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) * (e : ℝ)) := by
    push_cast
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg M₁) (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hd_lo) hR₁_pos.le) he_pos.le)
  have hint_le : ‖∫ ξ : ℝ, J_xi ξ‖ ≤ Real.pi * C_sep * (Real.sqrt (2 * (K₁ : ℝ)) * B_A) * Real.sqrt B_sq := by
    calc ‖∫ ξ : ℝ, J_xi ξ‖ ≤ ∫ ξ : ℝ, ‖J_xi ξ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : ℝ, (C_sep * (Real.sqrt (2 * (K₁ : ℝ)) * B_A) * Real.sqrt B_sq) * (1 + ξ ^ 2)⁻¹ :=
          integral_mono hJ_int.norm (integrable_inv_one_add_sq.const_mul _) fun ξ =>
            (hJ_pt ξ).trans_eq (by rw [div_eq_mul_inv]; ring)
      _ = (C_sep * (Real.sqrt (2 * (K₁ : ℝ)) * B_A) * Real.sqrt B_sq) * ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹ :=
          integral_const_mul _ _
      _ = Real.pi * C_sep * (Real.sqrt (2 * (K₁ : ℝ)) * B_A) * Real.sqrt B_sq := by
          rw [integral_univ_inv_one_add_sq]; ring
  calc ((M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) * ‖∫ ξ : ℝ, J_xi ξ‖
      ≤ ((M₁ : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) * (e : ℝ))) *
          (Real.pi * C_sep * (Real.sqrt (2 * (K₁ : ℝ)) * B_A) * Real.sqrt B_sq) :=
        mul_le_mul hpref_le hint_le (norm_nonneg _) (by positivity)
    _ = _ := by ring

end
end Bfi47
