import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WattProdAnalytic

/-!
Layer 3 (Extension 1d): Exact unit-fiber character sum, `m₁`-Poisson + reciprocity identity,
general `rpow` / divisor / dyadic tail bounds, and combined `(A₁, Ψ)` Fourier transform bounds
for `WattProdSieve.lean`.
-/

noncomputable section

namespace Bfi47Spec.Watt

open Finset Filter MeasureTheory Set Real
open scoped ComplexConjugate BigOperators ContDiff Topology FourierTransform

open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Bfi47Spec.Exc
open Bfi47Spec.Sparse
open Bfi47Spec.Weighted

/-! ### 1. Exact unit-fiber character sum (`unitFiberSum`) -/

private theorem int_sign_cases' {r : ℤ} (hr : r ≠ 0) : r.sign = 1 ∨ r.sign = -1 := by
  rcases lt_or_gt_of_ne hr with h | h
  · exact Or.inr (Int.sign_eq_neg_one_of_neg h)
  · exact Or.inl (Int.sign_eq_one_of_pos h)

private theorem sum_moebius_divisors_eq_coprime (n g : ℕ) (hg : 0 < g) :
    (∑ d ∈ g.divisors, if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) =
      if n.Coprime g then 1 else 0 := by
  have hfilter :
      (∑ d ∈ g.divisors, if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) =
        ∑ d ∈ (Nat.gcd n g).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hdg, _⟩, hdn⟩; exact ⟨⟨hdn, hdg⟩, fun h => hg.ne' (Nat.gcd_eq_zero_iff.mp h).2⟩
    · rintro ⟨⟨hdn, hdg⟩, _⟩; exact ⟨⟨hdg, hg.ne'⟩, hdn⟩
  rw [hfilter]
  have hmz : (∑ d ∈ (Nat.gcd n g).divisors, (ArithmeticFunction.moebius d : ℤ)) =
      if Nat.gcd n g = 1 then 1 else 0 := by
    have h1 := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd n g))
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply] at h1
    simpa [ArithmeticFunction.one_apply] using h1
  have hcast := congrArg (fun z : ℤ => (z : ℂ)) hmz
  rw [Int.cast_sum] at hcast
  rw [hcast]
  by_cases h : n.Coprime g
  · rw [ite_eq_left h, ite_eq_left h]; simp
  · rw [ite_eq_right h, ite_eq_right h]; simp

private theorem geom_sum_exp_div_nat {h : ℕ} (hh : 0 < h) (m : ℤ) :
    (∑ k ∈ Finset.range h,
        Complex.exp (2 * ↑Real.pi * Complex.I * (((m * (k : ℤ) : ℤ) : ℝ) / (h : ℝ)))) =
      if (h : ℤ) ∣ m then (h : ℂ) else 0 := by
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  let ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * ((m : ℝ) / (h : ℝ)))
  have hpow (k : ℕ) :
      Complex.exp (2 * ↑Real.pi * Complex.I * (((m * (k : ℤ) : ℤ) : ℝ) / (h : ℝ))) = ζ ^ k := by
    unfold ζ
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hpow]
  by_cases hdvd : (h : ℤ) ∣ m
  · rw [ite_eq_left hdvd]
    obtain ⟨q, hq⟩ := hdvd
    have hζ1 : ζ = 1 := by
      unfold ζ
      have harg : ((m : ℝ) : ℂ) / ((h : ℝ) : ℂ) = (q : ℂ) := by
        have hmC : (m : ℂ) = (h : ℂ) * (q : ℂ) := by exact_mod_cast hq
        have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
        simp only [Complex.ofReal_intCast, Complex.ofReal_natCast]
        rw [hmC, mul_div_cancel_left₀ _ hhC]
      rw [harg]
      have h2 : 2 * ↑Real.pi * Complex.I * (q : ℂ) = (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by ring
      rw [h2]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hζ1]
  · rw [ite_eq_right hdvd]
    have hζne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
      have heq : (((m : ℝ) / (h : ℝ) : ℝ) : ℂ) = ((q : ℝ) : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc (2 * ↑Real.pi * Complex.I) * (((m : ℝ) / (h : ℝ) : ℝ) : ℂ)
            = 2 * ↑Real.pi * Complex.I * ((m : ℝ) / (h : ℝ)) := by push_cast; ring
          _ = (q : ℂ) * (2 * ↑Real.pi * Complex.I) := hq
          _ = (2 * ↑Real.pi * Complex.I) * ((q : ℝ) : ℂ) := by push_cast; ring
      have hreal : (m : ℝ) / (h : ℝ) = (q : ℝ) := Complex.ofReal_injective heq
      have hmul : (m : ℝ) = (h : ℝ) * (q : ℝ) := ((div_eq_iff hhR.ne').mp hreal).trans (mul_comm _ _)
      have hint : m = (h : ℤ) * q := by exact_mod_cast hmul
      exact hdvd ⟨q, hint⟩
    have hζh : ζ ^ h = 1 := by
      unfold ζ
      rw [← Complex.exp_nat_mul]
      have harg : (h : ℂ) * (2 * ↑Real.pi * Complex.I * ((m : ℝ) / (h : ℝ))) =
          (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
        simp only [Complex.ofReal_intCast, Complex.ofReal_natCast]
        field_simp [hhC]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [geom_sum_eq hζne, hζh, sub_self, zero_div]

/-- Exact evaluation of the character sum over the fiber of `(ZMod (g * Q₀))ˣ → (ZMod Q₀)ˣ` above `v₀`. -/
theorem unitFiberSum {g Q₀ : ℕ} [NeZero g] [NeZero Q₀] [NeZero (g * Q₀)]
    (v₀ : (ZMod Q₀)ˣ) (M₂ : ℤ) :
    (∑ v ∈ (Finset.univ : Finset (ZMod (g * Q₀))ˣ).filter
        (fun v => Units.map (ZMod.castHom (dvd_mul_left Q₀ g) (ZMod Q₀)).toMonoidHom v = v₀),
        ZMod.stdAddChar ((M₂ : ZMod (g * Q₀)) * (v : ZMod (g * Q₀)))) =
      ∑ d ∈ g.divisors,
        if hd : d.Coprime Q₀ ∧ ((g / d : ℕ) : ℤ) ∣ M₂ then
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((g / d : ℕ) : ℂ) *
            ZMod.stdAddChar (((M₂ / ((g / d : ℕ) : ℤ) : ℤ) : ZMod Q₀) *
              (((ZMod.unitOfCoprime d hd.1)⁻¹ : (ZMod Q₀)ˣ) : ZMod Q₀) * (v₀ : ZMod Q₀))
        else 0 := by
  have hg_pos : 0 < g := NeZero.pos g
  have hQ0_pos : 0 < Q₀ := NeZero.pos Q₀
  have hgQ_pos : 0 < g * Q₀ := Nat.mul_pos hg_pos hQ0_pos
  have hg_R : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hQ0_R : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ0_pos
  let x₀ : ℕ := (v₀ : ZMod Q₀).val
  have hx0_lt : x₀ < Q₀ := ZMod.val_lt (v₀ : ZMod Q₀)
  have hx0_cop : x₀.Coprime Q₀ := (ZMod.isUnit_iff_coprime x₀ Q₀).mp (by
    change IsUnit (((v₀ : ZMod Q₀).val : ℕ) : ZMod Q₀)
    rw [ZMod.natCast_zmod_val]; exact v₀.isUnit)
  -- Step 1: Reindex fiber `v` to `j ∈ Finset.range g` with `(x₀ + j * Q₀).Coprime g`.
  have hreindex :
      (∑ v ∈ (Finset.univ : Finset (ZMod (g * Q₀))ˣ).filter
          (fun v => Units.map (ZMod.castHom (dvd_mul_left Q₀ g) (ZMod Q₀)).toMonoidHom v = v₀),
          ZMod.stdAddChar ((M₂ : ZMod (g * Q₀)) * (v : ZMod (g * Q₀)))) =
        ∑ j ∈ (Finset.range g).filter (fun j => (x₀ + j * Q₀).Coprime g),
          ZMod.stdAddChar ((M₂ : ZMod (g * Q₀)) * ((x₀ + j * Q₀ : ℕ) : ZMod (g * Q₀))) := by
    symm
    refine Finset.sum_bij (fun j hj => ZMod.unitOfCoprime (x₀ + j * Q₀)
        (by
          have hcg : (x₀ + j * Q₀).Coprime g := (Finset.mem_filter.mp hj).2
          have hcQ : (x₀ + j * Q₀).Coprime Q₀ := by
            rw [Nat.coprime_comm]
            have : (x₀ + j * Q₀) % Q₀ = x₀ % Q₀ := by simp [Nat.add_mul_mod_self_right]
            rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, this, ← Nat.gcd_rec, Nat.gcd_comm]
            exact hx0_cop
          exact hcg.mul_right hcQ)) ?_ ?_ ?_ ?_
    · intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      apply Units.ext
      change ZMod.castHom (dvd_mul_left Q₀ g) (ZMod Q₀) ((x₀ + j * Q₀ : ℕ) : ZMod (g * Q₀)) = (v₀ : ZMod Q₀)
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      exact ZMod.natCast_zmod_val (v₀ : ZMod Q₀)
    · intro j₁ hj₁ j₂ hj₂ heq
      have hval : ((x₀ + j₁ * Q₀ : ℕ) : ZMod (g * Q₀)) = ((x₀ + j₂ * Q₀ : ℕ) : ZMod (g * Q₀)) :=
        congrArg Units.val heq
      have h1 : x₀ + j₁ * Q₀ < g * Q₀ := by
        have hj1 : j₁ + 1 ≤ g := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
        have : (j₁ + 1) * Q₀ ≤ g * Q₀ := Nat.mul_le_mul_right Q₀ hj1
        nlinarith
      have h2 : x₀ + j₂ * Q₀ < g * Q₀ := by
        have hj2 : j₂ + 1 ≤ g := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
        have : (j₂ + 1) * Q₀ ≤ g * Q₀ := Nat.mul_le_mul_right Q₀ hj2
        nlinarith
      have hmod := congrArg ZMod.val hval
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hmod
      have hmul : j₁ * Q₀ = j₂ * Q₀ := by omega
      exact Nat.eq_of_mul_eq_mul_right hQ0_pos hmul
    · intro v hv
      have hproj : Units.map (ZMod.castHom (dvd_mul_left Q₀ g) (ZMod Q₀)).toMonoidHom v = v₀ :=
        (Finset.mem_filter.mp hv).2
      have hmod : (v : ZMod (g * Q₀)).val % Q₀ = x₀ := by
        have hc : ((v : ZMod (g * Q₀)).val : ZMod Q₀) = (v₀ : ZMod Q₀) := by
          have := congrArg Units.val hproj
          change ZMod.castHom (dvd_mul_left Q₀ g) (ZMod Q₀) (v : ZMod (g * Q₀)) = (v₀ : ZMod Q₀) at this
          conv_lhs at this => rw [← ZMod.natCast_zmod_val (v : ZMod (g * Q₀))]
          rwa [map_natCast] at this
        have := congrArg ZMod.val hc
        rwa [ZMod.val_natCast] at this
      let j := (v : ZMod (g * Q₀)).val / Q₀
      have hv_eq : x₀ + j * Q₀ = (v : ZMod (g * Q₀)).val := by
        have := Nat.div_add_mod (v : ZMod (g * Q₀)).val Q₀
        rw [hmod] at this
        dsimp only [j]; linarith
      have hj_lt : j < g := (Nat.div_lt_iff_lt_mul hQ0_pos).mpr (ZMod.val_lt (v : ZMod (g * Q₀)))
      have hj_cop : (x₀ + j * Q₀).Coprime g := by
        rw [hv_eq]
        have hu : ((v : ZMod (g * Q₀)).val).Coprime (g * Q₀) :=
          (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact v.isUnit)
        exact hu.coprime_mul_right_right
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hj_cop⟩, ?_⟩
      apply Units.ext
      change ((x₀ + j * Q₀ : ℕ) : ZMod (g * Q₀)) = (v : ZMod (g * Q₀))
      rw [hv_eq, ZMod.natCast_zmod_val]
    · intro j _; rfl
  rw [hreindex]
  -- Step 2: Expand coprimality to `g` via Möbius and swap `∑ d ∈ g.divisors` outside `∑ j ∈ range g`.
  have hmob :
      (∑ j ∈ (Finset.range g).filter (fun j => (x₀ + j * Q₀).Coprime g),
          ZMod.stdAddChar ((M₂ : ZMod (g * Q₀)) * ((x₀ + j * Q₀ : ℕ) : ZMod (g * Q₀)))) =
        ∑ d ∈ g.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ j ∈ (Finset.range g).filter (fun j => d ∣ x₀ + j * Q₀),
            ZMod.stdAddChar ((M₂ : ZMod (g * Q₀)) * ((x₀ + j * Q₀ : ℕ) : ZMod (g * Q₀))) := by
    rw [Finset.sum_filter]
    have hpt (j : ℕ) :
        (if (x₀ + j * Q₀).Coprime g then
          ZMod.stdAddChar ((M₂ : ZMod (g * Q₀)) * ((x₀ + j * Q₀ : ℕ) : ZMod (g * Q₀))) else 0) =
        ∑ d ∈ g.divisors,
          if d ∣ x₀ + j * Q₀ then
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
              ZMod.stdAddChar ((M₂ : ZMod (g * Q₀)) * ((x₀ + j * Q₀ : ℕ) : ZMod (g * Q₀)))
          else 0 := by
      have h1 := sum_moebius_divisors_eq_coprime (x₀ + j * Q₀) g hg_pos
      have h2 := congrArg (fun z : ℂ => z * ZMod.stdAddChar ((M₂ : ZMod (g * Q₀)) * ((x₀ + j * Q₀ : ℕ) : ZMod (g * Q₀)))) h1
      rw [Finset.sum_mul] at h2
      have h3 : (if (x₀ + j * Q₀).Coprime g then (1 : ℂ) else 0) *
          ZMod.stdAddChar ((M₂ : ZMod (g * Q₀)) * ((x₀ + j * Q₀ : ℕ) : ZMod (g * Q₀))) =
          if (x₀ + j * Q₀).Coprime g then
            ZMod.stdAddChar ((M₂ : ZMod (g * Q₀)) * ((x₀ + j * Q₀ : ℕ) : ZMod (g * Q₀))) else 0 := by
        split_ifs <;> simp
      rw [h3] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [hmob]
  -- Step 3: Evaluate the inner `j`-sum for each `d ∈ g.divisors`.
  refine Finset.sum_congr rfl fun d hd_mem => ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_mem
  have hd_dvd : d ∣ g := Nat.dvd_of_mem_divisors hd_mem
  let h_g := g / d
  have hg_eq : d * h_g = g := Nat.mul_div_cancel' hd_dvd
  have hhg_pos : 0 < h_g := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hg_eq; omega
  have : NeZero d := ⟨hd_pos.ne'⟩
  by_cases hcop : d.Coprime Q₀
  · -- Pick unique `j₀ < d` with `d ∣ x₀ + j₀ * Q₀`.
    let uQ : (ZMod d)ˣ := ZMod.unitOfCoprime Q₀ hcop.symm
    let j₀ : ℕ := ((-(x₀ : ZMod d)) * (↑uQ⁻¹ : ZMod d)).val
    have hj0_lt : j₀ < d := ZMod.val_lt _
    have hj0_dvd : d ∣ x₀ + j₀ * Q₀ := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      have h1 : (j₀ : ZMod d) = (-(x₀ : ZMod d)) * (↑uQ⁻¹ : ZMod d) := ZMod.natCast_zmod_val _
      have h2 : (Q₀ : ZMod d) = (uQ : ZMod d) := (ZMod.coe_unitOfCoprime Q₀ hcop.symm).symm
      rw [h1, h2, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, add_neg_cancel]
    have hiff_j (j : ℕ) : d ∣ x₀ + j * Q₀ ↔ j % d = j₀ := by
      constructor
      · intro hdj
        have hz1 : ((x₀ + j * Q₀ : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdj
        have hz2 : ((x₀ + j₀ * Q₀ : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hj0_dvd
        have hsub : ((j : ZMod d) - (j₀ : ZMod d)) * (uQ : ZMod d) = 0 := by
          have hQ : (Q₀ : ZMod d) = (uQ : ZMod d) := (ZMod.coe_unitOfCoprime Q₀ hcop.symm).symm
          push_cast at hz1 hz2
          rw [hQ] at hz1 hz2
          linear_combination hz1 - hz2
        have hjeq : (j : ZMod d) = (j₀ : ZMod d) := by
          have hmul := congrArg (fun z : ZMod d => z * (↑uQ⁻¹ : ZMod d)) hsub
          rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, zero_mul] at hmul
          exact sub_eq_zero.mp hmul
        have := congrArg ZMod.val hjeq
        rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hj0_lt] at this
      · intro hmod
        have hjeq : (j : ZMod d) = (j₀ : ZMod d) := by
          rw [← Nat.div_add_mod j d, hmod]; push_cast; simp
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast; rw [hjeq]
        exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hj0_dvd
    -- Reindex `j ∈ (range g).filter (d ∣ x₀ + j * Q₀)` as `j = j₀ + k * d` for `k ∈ range h_g`.
    have hinner_eq :
        (∑ j ∈ (Finset.range g).filter (fun j => d ∣ x₀ + j * Q₀),
            ZMod.stdAddChar ((M₂ : ZMod (g * Q₀)) * ((x₀ + j * Q₀ : ℕ) : ZMod (g * Q₀)))) =
          ZMod.stdAddChar ((M₂ : ZMod (g * Q₀)) * ((x₀ + j₀ * Q₀ : ℕ) : ZMod (g * Q₀))) *
            ∑ k ∈ Finset.range h_g,
              Complex.exp (2 * ↑Real.pi * Complex.I * (((M₂ * (k : ℤ) : ℤ) : ℝ) / (h_g : ℝ))) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun k _ => j₀ + k * d) ?_ ?_ ?_ ?_
      · intro k hk
        have hk_lt : k < h_g := Finset.mem_range.mp hk
        have hlt : j₀ + k * d < g := by
          have h1 : (k + 1) * d ≤ h_g * d := Nat.mul_le_mul_right d hk_lt
          rw [mul_comm h_g d, hg_eq] at h1
          nlinarith
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, (hiff_j _).mpr ?_⟩
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj0_lt]
      · intro k₁ _ k₂ _ heq
        have : k₁ * d = k₂ * d := by omega
        exact Nat.eq_of_mul_eq_mul_right hd_pos this
      · intro j hj
        have hj_lt : j < g := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have hmod : j % d = j₀ := (hiff_j j).mp (Finset.mem_filter.mp hj).2
        let k := j / d
        have hk_lt : k < h_g := (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [mul_comm, hg_eq]; exact hj_lt)
        refine ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
        have := Nat.div_add_mod j d
        rw [hmod] at this
        dsimp only [k]; linarith
      · intro k _
        have harg : (M₂ : ZMod (g * Q₀)) * ((x₀ + (j₀ + k * d) * Q₀ : ℕ) : ZMod (g * Q₀)) =
            ((M₂ * ((x₀ + j₀ * Q₀ : ℕ) : ℤ) : ℤ) : ZMod (g * Q₀)) +
            ((M₂ * ((k * d * Q₀ : ℕ) : ℤ) : ℤ) : ZMod (g * Q₀)) := by
          push_cast; ring
        have harg0 : (M₂ : ZMod (g * Q₀)) * ((x₀ + j₀ * Q₀ : ℕ) : ZMod (g * Q₀)) =
            ((M₂ * ((x₀ + j₀ * Q₀ : ℕ) : ℤ) : ℤ) : ZMod (g * Q₀)) := by push_cast; rfl
        rw [harg, harg0, AddChar.map_add_eq_mul]
        congr 1
        rw [ZMod.stdAddChar_coe]
        congr 1
        have hgC : (g : ℂ) = (d : ℂ) * (h_g : ℂ) := by exact_mod_cast hg_eq.symm
        have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        have hhgC : (h_g : ℂ) ≠ 0 := by exact_mod_cast hhg_pos.ne'
        have hQ0C : (Q₀ : ℂ) ≠ 0 := by exact_mod_cast hQ0_pos.ne'
        push_cast; rw [hgC]; field_simp [hdC, hhgC, hQ0C]
    rw [hinner_eq, geom_sum_exp_div_nat hhg_pos M₂]
    by_cases hM : (h_g : ℤ) ∣ M₂
    · have hcond : d.Coprime Q₀ ∧ ((g / d : ℕ) : ℤ) ∣ M₂ := ⟨hcop, hM⟩
      rw [dite_eq_left hcond, ite_eq_left hM]
      obtain ⟨w_d, hw_d⟩ := hj0_dvd
      have hwd_mod : (w_d : ZMod Q₀) = (((ZMod.unitOfCoprime d hcop)⁻¹ : (ZMod Q₀)ˣ) : ZMod Q₀) * (v₀ : ZMod Q₀) := by
        let ud : (ZMod Q₀)ˣ := ZMod.unitOfCoprime d hcop
        have hmul : (ud : ZMod Q₀) * (w_d : ZMod Q₀) = (v₀ : ZMod Q₀) := by
          have hud : (ud : ZMod Q₀) = (d : ZMod Q₀) := ZMod.coe_unitOfCoprime d hcop
          rw [hud, ← Nat.cast_mul, ← hw_d, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
          exact ZMod.natCast_zmod_val (v₀ : ZMod Q₀)
        have h2 := congrArg (fun z : ZMod Q₀ => (↑ud⁻¹ : ZMod Q₀) * z) hmul
        simpa [← mul_assoc, ud.inv_val] using h2
      have hch_eq :
          ZMod.stdAddChar ((M₂ : ZMod (g * Q₀)) * ((x₀ + j₀ * Q₀ : ℕ) : ZMod (g * Q₀))) =
            ZMod.stdAddChar (((M₂ / ((g / d : ℕ) : ℤ) : ℤ) : ZMod Q₀) *
              (((ZMod.unitOfCoprime d hcop)⁻¹ : (ZMod Q₀)ˣ) : ZMod Q₀) * (v₀ : ZMod Q₀)) := by
        rw [mul_assoc, ← hwd_mod]
        have harg1 : (M₂ : ZMod (g * Q₀)) * ((x₀ + j₀ * Q₀ : ℕ) : ZMod (g * Q₀)) =
            ((M₂ * ((x₀ + j₀ * Q₀ : ℕ) : ℤ) : ℤ) : ZMod (g * Q₀)) := by push_cast; rfl
        have harg2 : ((M₂ / ((g / d : ℕ) : ℤ) : ℤ) : ZMod Q₀) * (w_d : ZMod Q₀) =
            (((M₂ / (h_g : ℤ)) * (w_d : ℤ) : ℤ) : ZMod Q₀) := by push_cast; rfl
        rw [harg1, harg2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
        congr 1
        have hM_mul : (h_g : ℤ) * (M₂ / (h_g : ℤ)) = M₂ := Int.mul_ediv_cancel' hM
        have hgC : (g : ℂ) = (d : ℂ) * (h_g : ℂ) := by exact_mod_cast hg_eq.symm
        have hMC : (M₂ : ℂ) = (h_g : ℂ) * ((M₂ / (h_g : ℤ) : ℤ) : ℂ) := by exact_mod_cast hM_mul.symm
        have hwC : ((x₀ + j₀ * Q₀ : ℕ) : ℂ) = (d : ℂ) * (w_d : ℂ) := by exact_mod_cast hw_d
        have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        have hhgC : (h_g : ℂ) ≠ 0 := by exact_mod_cast hhg_pos.ne'
        have hQ0C : (Q₀ : ℂ) ≠ 0 := by exact_mod_cast hQ0_pos.ne'
        push_cast at hwC ⊢
        rw [hgC, hMC, hwC]; field_simp [hdC, hhgC, hQ0C]
      rw [hch_eq]; ring
    · have hnot : ¬ (d.Coprime Q₀ ∧ ((g / d : ℕ) : ℤ) ∣ M₂) := fun h => hM h.2
      rw [dite_eq_right hnot, ite_eq_right hM, mul_zero, mul_zero]
  · have hnot : ¬ (d.Coprime Q₀ ∧ ((g / d : ℕ) : ℤ) ∣ M₂) := fun h => hcop h.1
    rw [dite_eq_right hnot]
    have hempty : ((Finset.range g).filter (fun j => d ∣ x₀ + j * Q₀)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _ hdj
      let p := (Nat.gcd d Q₀).minFac
      have hg_ne1 : Nat.gcd d Q₀ ≠ 1 := hcop
      have hp_prime : p.Prime := Nat.minFac_prime hg_ne1
      have hp_d : p ∣ d := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left d Q₀)
      have hp_Q : p ∣ Q₀ := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right d Q₀)
      have hp_sum : p ∣ x₀ + j * Q₀ := dvd_trans hp_d hdj
      have hp_x0 : p ∣ x₀ := (Nat.dvd_add_left (dvd_mul_of_dvd_right hp_Q j)).mp hp_sum
      have hp_1 : p ∣ 1 := by
        rw [← hx0_cop.gcd_eq_one]; exact Nat.dvd_gcd hp_x0 hp_Q
      exact hp_prime.not_dvd_one hp_1
    rw [hempty, Finset.sum_empty, mul_zero]

/-! ### 2. Exact `m₁`-Poisson + unit-fiber + signed reciprocity identity -/

private theorem kloosterman_m1_poisson_step1 {A₁ : ℝ → ℂ} {M : ℝ} {Q f₁ f₂ m₂ : ℕ} {ε : ℤ}
    [NeZero Q] (hM : 0 < M) (hA₁_sm : ContDiff ℝ 2 A₁)
    (hA₁_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ x = 0) :
    (∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        A₁ (m₁ : ℝ) * kloostermanSum Q
          ((-(ε * ((f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod Q)
          ((-(ε * ((f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod Q)) =
      ∑ u : (ZMod Q)ˣ,
        ZMod.stdAddChar (((-(ε * ((f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod Q) * (↑u⁻¹ : ZMod Q)) *
          ∑' r₁ : ℤ, if (r₁ : ZMod Q) = (ε : ZMod Q) * (f₁ : ZMod Q) * (u : ZMod Q) then
            𝓕 A₁ ((r₁ : ℝ) / (Q : ℝ)) else 0 := by
  have hQ_pos : 0 < Q := NeZero.pos Q
  unfold kloostermanSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hfactor :
      (∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        A₁ (m₁ : ℝ) * ZMod.stdAddChar (((-(ε * ((f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod Q) * (u : ZMod Q) +
          ((-(ε * ((f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod Q) * (↑u⁻¹ : ZMod Q))) =
      ZMod.stdAddChar (((-(ε * ((f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod Q) * (↑u⁻¹ : ZMod Q)) *
        ∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          A₁ (m₁ : ℝ) * ZMod.stdAddChar ((((-(ε * (f₁ : ℤ) * ((u : ZMod Q).val : ℤ)) : ℤ) * (m₁ : ℤ) : ℤ) : ZMod Q)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [AddChar.map_add_eq_mul]
    have harg : ((-(ε * ((f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod Q) * (u : ZMod Q) =
        ((((-(ε * (f₁ : ℤ) * ((u : ZMod Q).val : ℤ)) : ℤ) * (m₁ : ℤ) : ℤ) : ZMod Q)) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [harg]; ring
  rw [hfactor]
  refine congrArg (ZMod.stdAddChar _ * ·) ?_
  rw [poisson_twisted_c2 (by positivity : 0 < M / 2) (by linarith) hA₁_sm hA₁_supp
    (-(ε * (f₁ : ℤ) * ((u : ZMod Q).val : ℤ)))]
  let a : ℤ := ε * (f₁ : ℤ) * ((u : ZMod Q).val : ℤ)
  have hrew_lhs :
      (∑' k : ℤ, 𝓕 A₁ (((k * (Q : ℤ) - (-a) : ℤ) : ℝ) / (Q : ℝ))) =
        ∑' k : ℤ, 𝓕 A₁ (((k * (Q : ℤ) + a : ℤ) : ℝ) / (Q : ℝ)) :=
    tsum_congr fun k => congrArg (𝓕 A₁) (by push_cast; ring)
  rw [hrew_lhs]
  let f_inj : ℤ → ℤ := fun k => k * (Q : ℤ) + a
  have hinj : Function.Injective f_inj := fun k₁ k₂ h => by
    dsimp only [f_inj] at h
    have hsub : (k₁ - k₂) * (Q : ℤ) = 0 := by linarith
    have : k₁ - k₂ = 0 := (mul_eq_zero.mp hsub).resolve_right (by exact_mod_cast hQ_pos.ne')
    linarith
  have hrange (r₁ : ℤ) : (r₁ ∈ Set.range f_inj) ↔
      (r₁ : ZMod Q) = (ε : ZMod Q) * (f₁ : ZMod Q) * (u : ZMod Q) := by
    have ha_mod : (a : ZMod Q) = (ε : ZMod Q) * (f₁ : ZMod Q) * (u : ZMod Q) := by
      unfold a; push_cast; rw [ZMod.natCast_zmod_val]
    rw [← ha_mod]
    constructor
    · rintro ⟨k, rfl⟩; unfold f_inj; push_cast; simp
    · intro hmod
      have hdvd : (Q : ℤ) ∣ (r₁ - a) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
        push_cast; rw [hmod, sub_self])
      obtain ⟨k, hk⟩ := hdvd
      exact ⟨k, by unfold f_inj; linarith⟩
  have hts := Function.Injective.tsum_eq hinj
    (f := fun r₁ : ℤ => if (r₁ : ZMod Q) = (ε : ZMod Q) * (f₁ : ZMod Q) * (u : ZMod Q) then
      𝓕 A₁ ((r₁ : ℝ) / (Q : ℝ)) else 0)
    (fun r₁ hr₁ => by
      rw [Function.mem_support] at hr₁
      by_contra hnot
      apply hr₁
      exact ite_eq_right fun h => hnot ((hrange r₁).mpr h))
  rw [← hts]
  refine tsum_congr fun k => ?_
  have hmem : f_inj k ∈ Set.range f_inj := ⟨k, rfl⟩
  rw [ite_eq_left ((hrange _).mp hmem)]

private theorem fourier_A1_summable {A₁ : ℝ → ℂ} {M : ℝ} {Q : ℕ} [NeZero Q]
    (hM : 0 < M) (hA₁_sm : ContDiff ℝ 2 A₁)
    (hA₁_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ x = 0) :
    Summable (fun r₁ : ℤ => ‖𝓕 A₁ ((r₁ : ℝ) / (Q : ℝ))‖) := by
  have hQ_R : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast NeZero.pos Q
  obtain ⟨M₀, hM₀, hb0⟩ : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ x, ‖A₁ x‖ ≤ M₀ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA₁_sm.continuous.continuousOn
    refine ⟨max 0 C, le_max_left _ _, fun x => ?_⟩
    by_cases hx : x ∈ Set.Icc (M / 2) (2 * M)
    · exact (hC x hx).trans (le_max_right _ _)
    · rw [hA₁_supp x hx, norm_zero]; exact le_max_left _ _
  obtain ⟨M₂, hM₂, hb2⟩ : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ x, ‖iteratedDeriv 2 A₁ x‖ ≤ M₂ := by
    have hc := hA₁_sm.continuous_iteratedDeriv 2 le_rfl
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max 0 C, le_max_left _ _, fun x => ?_⟩
    by_cases hx : x ∈ Set.Icc (M / 2) (2 * M)
    · exact (hC x hx).trans (le_max_right _ _)
    · have hev : A₁ =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy; exact hA₁_supp y hy
      rw [hev.iteratedDeriv_eq]; simp
  have hs_inv : Summable (fun r₁ : ℤ => (1 + (r₁ : ℝ) ^ 2)⁻¹) := by
    have hs := Real.summable_abs_int_rpow (show (1 : ℝ) < 2 by norm_num)
    have h0 : Summable (fun m : ℤ => if m = 0 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) (fun m hm => ite_eq_right (Finset.notMem_singleton.mp hm))
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) (hs.add h0)
    by_cases hm : m = 0
    · subst hm; simp
    · have hle : (1 + (m : ℝ) ^ 2)⁻¹ ≤ |(m : ℝ)| ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs]
        exact inv_anti₀ (by positivity) (by linarith)
      have hnn : 0 ≤ (if m = 0 then (1 : ℝ) else 0) := by rw [ite_eq_right hm]
      linarith
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r₁ => ?_)
    (hs_inv.mul_left ((2 * M - M / 2) * (M₀ + M₂ * (Q : ℝ) ^ 2)))
  obtain ⟨h0, h2⟩ := fourier_ck_decay (k := 2) (by linarith : M / 2 ≤ 2 * M) hM₀ hM₂ hA₁_sm hA₁_supp hb0 hb2
    ((r₁ : ℝ) / (Q : ℝ))
  have h2pi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have h2' : (r₁ : ℝ) ^ 2 * ‖𝓕 A₁ ((r₁ : ℝ) / (Q : ℝ))‖ ≤ (2 * M - M / 2) * M₂ * (Q : ℝ) ^ 2 := by
    have habs : |(r₁ : ℝ) / (Q : ℝ)| = |(r₁ : ℝ)| / (Q : ℝ) := by rw [abs_div, abs_of_pos hQ_R]
    rw [habs] at h2
    have hmul := mul_le_mul_of_nonneg_right h2 (sq_nonneg (Q : ℝ))
    have hlhs : (2 * Real.pi * (|(r₁ : ℝ)| / (Q : ℝ))) ^ 2 * ‖𝓕 A₁ ((r₁ : ℝ) / (Q : ℝ))‖ * (Q : ℝ) ^ 2 =
        (2 * Real.pi) ^ 2 * (r₁ : ℝ) ^ 2 * ‖𝓕 A₁ ((r₁ : ℝ) / (Q : ℝ))‖ := by
      rw [mul_pow, div_pow, sq_abs]; field_simp [hQ_R.ne']
    rw [hlhs] at hmul
    calc (r₁ : ℝ) ^ 2 * ‖𝓕 A₁ ((r₁ : ℝ) / (Q : ℝ))‖
        = 1 * (r₁ : ℝ) ^ 2 * ‖𝓕 A₁ ((r₁ : ℝ) / (Q : ℝ))‖ := by ring
      _ ≤ (2 * Real.pi) ^ 2 * (r₁ : ℝ) ^ 2 * ‖𝓕 A₁ ((r₁ : ℝ) / (Q : ℝ))‖ := by gcongr
      _ ≤ (2 * M - M / 2) * M₂ * (Q : ℝ) ^ 2 := hmul
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hcomb : (1 + (r₁ : ℝ) ^ 2) * ‖𝓕 A₁ ((r₁ : ℝ) / (Q : ℝ))‖ ≤
      (2 * M - M / 2) * (M₀ + M₂ * (Q : ℝ) ^ 2) := by linarith
  linarith

/-- Exact evaluation of `∑ m₁, A₁(m₁) * kloostermanSum Q (-ε f₁ m₁) (-ε f₂ m₂)` via `m₁`-Poisson,
`unitFiberSum`, and `stdAddChar_reciprocity_signed` when `1 ≤ f₁ < Q` and `|ε| = 1`. -/
theorem kloosterman_m1_poisson {A₁ : ℝ → ℂ} {M : ℝ} {Q f₁ f₂ m₂ : ℕ} {ε : ℤ}
    [NeZero Q] (hM : 0 < M) (hA₁_sm : ContDiff ℝ 2 A₁)
    (hA₁_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ x = 0)
    (hε : |ε| = 1) (hf₁_pos : 1 ≤ f₁) (hf₁_lt : f₁ < Q) (_hf₂_pos : 1 ≤ f₂) (_hm₂_pos : 1 ≤ m₂) :
    (∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        A₁ (m₁ : ℝ) * kloostermanSum Q
          ((-(ε * ((f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod Q)
          ((-(ε * ((f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod Q)) =
      ∑' r₁ : ℤ,
        if hr₁ : r₁ = 0 then 0 else
        let g := Nat.gcd f₁ Q
        if hdiv : (g : ℤ) ∣ r₁ ∧ (r₁ / (g : ℤ)).natAbs.Coprime (Q / g) then
          𝓕 A₁ ((r₁ : ℝ) / (Q : ℝ)) *
          ∑ d ∈ g.divisors,
            let h_g := g / d
            if hd : d ∣ g ∧ d.Coprime (Q / g) ∧ h_g ∣ (f₂ * m₂) then
              let R := (r₁ / (h_g : ℤ)).natAbs
              have : NeZero R := ⟨by
                have hhg_dvd : h_g ∣ g := Nat.div_dvd_of_dvd hd.1
                have hhg_r : (h_g : ℤ) ∣ r₁ := dvd_trans (Int.natCast_dvd_natCast.mpr hhg_dvd) hdiv.1
                intro h0
                have hq0 : r₁ / (h_g : ℤ) = 0 := Int.natAbs_eq_zero.mp h0
                have := Int.mul_ediv_cancel' hhg_r
                rw [hq0, mul_zero] at this; exact hr₁ this.symm⟩
              ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (h_g : ℂ) *
                ZMod.stdAddChar
                  ((((((f₂ * m₂) / h_g : ℕ) : ℤ) * ((f₁ / g : ℕ) : ℤ) * r₁.sign : ℤ) : ZMod R) *
                    (((Q / g : ℕ) : ZMod R))⁻¹) *
                Complex.exp (2 * ↑Real.pi * Complex.I *
                  (((-((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((r₁ : ℝ) * (Q : ℝ))) : ℝ) : ℂ))
            else 0
        else 0 := by
  have hQ_pos : 0 < Q := NeZero.pos Q
  have hQ_R : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hε_sq : ε * ε = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hε with h | h <;> rw [h] <;> decide
  have hε_ne : ε ≠ 0 := fun h => by simp [h] at hε
  let g := Nat.gcd f₁ Q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left Q hf₁_pos
  have hg_f₁ : g ∣ f₁ := Nat.gcd_dvd_left f₁ Q
  have hg_Q : g ∣ Q := Nat.gcd_dvd_right f₁ Q
  let f₁' := f₁ / g
  let Q₀ := Q / g
  have hf₁_eq : g * f₁' = f₁ := Nat.mul_div_cancel' hg_f₁
  have hQ_eq : g * Q₀ = Q := Nat.mul_div_cancel' hg_Q
  have hf₁'_pos : 0 < f₁' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hf₁_eq; omega
  have hQ0_pos : 0 < Q₀ := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hQ_eq; omega
  have hcop_f₁' : f₁'.Coprime Q₀ := Nat.coprime_div_gcd_div_gcd hg_pos
  have : NeZero g := ⟨hg_pos.ne'⟩
  have : NeZero Q₀ := ⟨hQ0_pos.ne'⟩
  have : NeZero (g * Q₀) := ⟨(Nat.mul_pos hg_pos hQ0_pos).ne'⟩
  rw [kloosterman_m1_poisson_step1 hM hA₁_sm hA₁_supp]
  have hF_summ : Summable (fun r₁ : ℤ => ‖𝓕 A₁ ((r₁ : ℝ) / (Q : ℝ))‖) :=
    fourier_A1_summable hM hA₁_sm hA₁_supp
  have hpull_u (u : (ZMod Q)ˣ) :
      ZMod.stdAddChar (((-(ε * ((f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod Q) * (↑u⁻¹ : ZMod Q)) *
        (∑' r₁ : ℤ, if (r₁ : ZMod Q) = (ε : ZMod Q) * (f₁ : ZMod Q) * (u : ZMod Q) then
          𝓕 A₁ ((r₁ : ℝ) / (Q : ℝ)) else 0) =
      ∑' r₁ : ℤ, if (r₁ : ZMod Q) = (ε : ZMod Q) * (f₁ : ZMod Q) * (u : ZMod Q) then
        𝓕 A₁ ((r₁ : ℝ) / (Q : ℝ)) *
          ZMod.stdAddChar (((-(ε * ((f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod Q) * (↑u⁻¹ : ZMod Q))
      else 0 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun r₁ => by split_ifs <;> ring
  simp_rw [hpull_u]
  rw [← Summable.tsum_finsetSum]
  swap
  · intro u _
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r₁ => ?_) hF_summ)
    split_ifs
    · have hch : ‖ZMod.stdAddChar (((-(ε * ((f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod Q) * (↑u⁻¹ : ZMod Q))‖ = 1 :=
        (ZMod.toCircle _).norm_coe
      rw [norm_mul, hch, mul_one]
    · simp [norm_nonneg]
  -- Step 3: Evaluate the finite `u`-sum for each fixed `r₁ : ℤ`.
  refine tsum_congr fun r₁ => ?_
  by_cases hr₁ : r₁ = 0
  · rw [dite_eq_left hr₁]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [ite_eq_right]
    intro hmod
    rw [hr₁, Int.cast_zero] at hmod
    have hf₁_zero : (f₁ : ZMod Q) = 0 := by
      have h1 := congrArg (fun z : ZMod Q => (ε : ZMod Q) * z * (↑u⁻¹ : ZMod Q)) hmod.symm
      have hε_cast : (ε : ZMod Q) * (ε : ZMod Q) = 1 := by rw [← Int.cast_mul, hε_sq, Int.cast_one]
      have hlhs : (ε : ZMod Q) * ((ε : ZMod Q) * (f₁ : ZMod Q) * (u : ZMod Q)) * (↑u⁻¹ : ZMod Q) =
          (f₁ : ZMod Q) := by
        calc (ε : ZMod Q) * ((ε : ZMod Q) * (f₁ : ZMod Q) * (u : ZMod Q)) * (↑u⁻¹ : ZMod Q)
            = ((ε : ZMod Q) * (ε : ZMod Q)) * (f₁ : ZMod Q) * ((u : ZMod Q) * (↑u⁻¹ : ZMod Q)) := by ring
          _ = 1 * (f₁ : ZMod Q) * 1 := by rw [hε_cast, ← Units.val_mul, mul_inv_cancel, Units.val_one]
          _ = (f₁ : ZMod Q) := by ring
      simpa [hlhs] using h1
    have hQdvd : Q ∣ f₁ := (ZMod.natCast_eq_zero_iff f₁ Q).mp hf₁_zero
    have := Nat.le_of_dvd hf₁_pos hQdvd
    omega
  rw [dite_eq_right hr₁]
  by_cases hdiv : (g : ℤ) ∣ r₁ ∧ (r₁ / (g : ℤ)).natAbs.Coprime Q₀
  · rw [dite_eq_left hdiv]
    obtain ⟨hg_r, hcop_r'⟩ := hdiv
    let r₁' : ℤ := r₁ / (g : ℤ)
    have hr₁_eq : (g : ℤ) * r₁' = r₁ := Int.mul_ediv_cancel' hg_r
    have hr₁'_ne : r₁' ≠ 0 := fun h0 => hr₁ (by rw [← hr₁_eq, h0, mul_zero])
    -- Define the unique residue `v₀ ∈ (ZMod Q₀)ˣ` with `v₀ = ε * f₁' * (r₁')⁻¹`.
    let u_f₁' : (ZMod Q₀)ˣ := ZMod.unitOfCoprime f₁' hcop_f₁'
    let u_r₁'abs : (ZMod Q₀)ˣ := ZMod.unitOfCoprime r₁'.natAbs hcop_r'
    have hε_u : IsUnit (ε : ZMod Q₀) := by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hε with h | h
      · rw [h, Int.cast_one]; exact isUnit_one
      · rw [h, Int.cast_neg, Int.cast_one]; exact isUnit_one.neg
    have hr₁'_u : IsUnit (r₁' : ZMod Q₀) := by
      have hsign : (r₁' : ZMod Q₀) = (r₁'.sign : ZMod Q₀) * (u_r₁'abs : ZMod Q₀) := by
        conv_lhs => rw [← Int.sign_mul_natAbs r₁']
        rw [Int.cast_mul, Int.cast_natCast, ZMod.coe_unitOfCoprime]
      rw [hsign]
      rcases int_sign_cases' hr₁'_ne with hs | hs
      · rw [hs, Int.cast_one, one_mul]; exact u_r₁'abs.isUnit
      · rw [hs, Int.cast_neg, Int.cast_one, neg_one_mul]; exact u_r₁'abs.isUnit.neg
    obtain ⟨u_ε, hu_ε⟩ := hε_u
    obtain ⟨u_r₁', hu_r₁'⟩ := hr₁'_u
    let v₀ : (ZMod Q₀)ˣ := u_ε * u_f₁' * u_r₁'⁻¹
    -- Characterize `(r₁ : ZMod Q) = ε * f₁ * u` as `castHom(u⁻¹) = v₀`!
    have hiff_u (u : (ZMod Q)ˣ) :
        ((r₁ : ZMod Q) = (ε : ZMod Q) * (f₁ : ZMod Q) * (u : ZMod Q)) ↔
          Units.map (ZMod.castHom (dvd_mul_left Q₀ g) (ZMod Q₀)).toMonoidHom
            (Units.map (ZMod.ringEquivCongr hQ_eq.symm).toRingHom.toMonoidHom u⁻¹) = v₀ := by
      -- Work directly via divisibility by `Q = g * Q₀`.
      have h1 : ((r₁ : ZMod Q) = (ε : ZMod Q) * (f₁ : ZMod Q) * (u : ZMod Q)) ↔
          (Q₀ : ℤ) ∣ (r₁' - ε * (f₁' : ℤ) * ((u : ZMod Q).val : ℤ)) := by
        constructor
        · intro hmod
          have hQ_dvd : (Q : ℤ) ∣ (r₁ - ε * (f₁ : ℤ) * ((u : ZMod Q).val : ℤ)) :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
              push_cast; rw [ZMod.natCast_zmod_val, hmod, sub_self])
          have hmul : (g : ℤ) * (Q₀ : ℤ) ∣ (g : ℤ) * (r₁' - ε * (f₁' : ℤ) * ((u : ZMod Q).val : ℤ)) := by
            have h1' : (g : ℤ) * (Q₀ : ℤ) = (Q : ℤ) := by exact_mod_cast hQ_eq
            have h2' : (g : ℤ) * (r₁' - ε * (f₁' : ℤ) * ((u : ZMod Q).val : ℤ)) =
                r₁ - ε * (f₁ : ℤ) * ((u : ZMod Q).val : ℤ) := by
              have hf : (g : ℤ) * (f₁' : ℤ) = (f₁ : ℤ) := by exact_mod_cast hf₁_eq
              linear_combination hr₁_eq - ε * ((u : ZMod Q).val : ℤ) * hf
            rw [h1', h2']; exact hQ_dvd
          exact (mul_dvd_mul_iff_left (by exact_mod_cast hg_pos.ne')).mp hmul
        · intro hQ0_dvd
          have hmul : (Q : ℤ) ∣ (r₁ - ε * (f₁ : ℤ) * ((u : ZMod Q).val : ℤ)) := by
            have h1' : (Q : ℤ) = (g : ℤ) * (Q₀ : ℤ) := by exact_mod_cast hQ_eq.symm
            have h2' : r₁ - ε * (f₁ : ℤ) * ((u : ZMod Q).val : ℤ) =
                (g : ℤ) * (r₁' - ε * (f₁' : ℤ) * ((u : ZMod Q).val : ℤ)) := by
              have hf : (g : ℤ) * (f₁' : ℤ) = (f₁ : ℤ) := by exact_mod_cast hf₁_eq
              linear_combination -hr₁_eq + ε * ((u : ZMod Q).val : ℤ) * hf
            rw [h1', h2']; exact mul_dvd_mul_left (g : ℤ) hQ0_dvd
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hmul
          push_cast at hz; rw [ZMod.natCast_zmod_val] at hz
          exact sub_eq_zero.mp hz
      rw [h1, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hcast_u : (Units.map (ZMod.castHom (dvd_mul_left Q₀ g) (ZMod Q₀)).toMonoidHom
          (Units.map (ZMod.ringEquivCongr hQ_eq.symm).toRingHom.toMonoidHom u) : ZMod Q₀) =
          (((u : ZMod Q).val : ℕ) : ZMod Q₀) := by
        change ZMod.castHom (dvd_mul_left Q₀ g) (ZMod Q₀)
          (ZMod.ringEquivCongr hQ_eq.symm (u : ZMod Q)) = _
        conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod Q)]
        rw [map_natCast, map_natCast]
      let u_Q0 : (ZMod Q₀)ˣ := Units.map (ZMod.castHom (dvd_mul_left Q₀ g) (ZMod Q₀)).toMonoidHom
        (Units.map (ZMod.ringEquivCongr hQ_eq.symm).toRingHom.toMonoidHom u)
      have hmap_inv : Units.map (ZMod.castHom (dvd_mul_left Q₀ g) (ZMod Q₀)).toMonoidHom
          (Units.map (ZMod.ringEquivCongr hQ_eq.symm).toRingHom.toMonoidHom u⁻¹) = u_Q0⁻¹ := by
        simp [u_Q0]
      rw [hmap_inv]
      push_cast; rw [← hcast_u]
      have hrew : (r₁' : ZMod Q₀) - (ε : ZMod Q₀) * (f₁' : ZMod Q₀) * (u_Q0 : ZMod Q₀) = 0 ↔
          u_Q0⁻¹ = v₀ := by
        have hf1u : (f₁' : ZMod Q₀) = (u_f₁' : ZMod Q₀) := (ZMod.coe_unitOfCoprime f₁' hcop_f₁').symm
        rw [sub_eq_zero, ← hu_r₁', ← hu_ε, hf1u]
        constructor
        · intro h
          have hunit : u_r₁' = u_ε * u_f₁' * u_Q0 := Units.ext (by simpa [Units.val_mul] using h)
          change u_Q0⁻¹ = u_ε * u_f₁' * u_r₁'⁻¹
          rw [hunit, mul_inv_rev, mul_inv_rev]
          calc u_Q0⁻¹ = (u_ε * u_ε⁻¹) * (u_f₁' * u_f₁'⁻¹) * u_Q0⁻¹ := by simp
            _ = u_ε * u_f₁' * (u_Q0⁻¹ * (u_f₁'⁻¹ * u_ε⁻¹)) := by
                simp only [mul_assoc, mul_left_comm, mul_comm]
        · intro h
          have h2 : u_Q0 = v₀⁻¹ := inv_eq_iff_eq_inv.mp h
          rw [h2]; unfold v₀
          have : (u_ε : ZMod Q₀) * (u_f₁' : ZMod Q₀) * ((u_ε * u_f₁' * u_r₁'⁻¹)⁻¹ : (ZMod Q₀)ˣ) = (u_r₁' : ZMod Q₀) := by
            have hu : (u_ε * u_f₁' * (u_ε * u_f₁' * u_r₁'⁻¹)⁻¹ : (ZMod Q₀)ˣ) = u_r₁' := by
              rw [mul_inv_rev, mul_inv_rev, inv_inv]
              calc u_ε * u_f₁' * (u_r₁' * (u_f₁'⁻¹ * u_ε⁻¹))
                  = (u_ε * u_ε⁻¹) * (u_f₁' * u_f₁'⁻¹) * u_r₁' := by
                      simp only [mul_assoc, mul_left_comm, mul_comm]
                _ = u_r₁' := by simp
            simpa [Units.val_mul] using congrArg Units.val hu
          exact this.symm
      exact hrew
    -- Pull `𝓕 A₁ (r₁ / Q)` out and reindex `u ↦ v := ringEquivCongr(u⁻¹)` to invoke `unitFiberSum`!
    have hfactor_F :
        (∑ u : (ZMod Q)ˣ, if (r₁ : ZMod Q) = (ε : ZMod Q) * (f₁ : ZMod Q) * (u : ZMod Q) then
            𝓕 A₁ ((r₁ : ℝ) / (Q : ℝ)) *
              ZMod.stdAddChar (((-(ε * ((f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod Q) * (↑u⁻¹ : ZMod Q))
          else 0) =
        𝓕 A₁ ((r₁ : ℝ) / (Q : ℝ)) *
          ∑ v ∈ (Finset.univ : Finset (ZMod (g * Q₀))ˣ).filter
            (fun v => Units.map (ZMod.castHom (dvd_mul_left Q₀ g) (ZMod Q₀)).toMonoidHom v = v₀),
            ZMod.stdAddChar (((-(ε * ((f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (g * Q₀)) * (v : ZMod (g * Q₀))) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      let e_u : (ZMod Q)ˣ ≃ (ZMod (g * Q₀))ˣ :=
        (Equiv.inv (ZMod Q)ˣ).trans (Units.mapEquiv (ZMod.ringEquivCongr hQ_eq.symm).toMulEquiv)
      refine Fintype.sum_equiv e_u _ _ fun u => ?_
      have he_eq : e_u u = Units.map (ZMod.ringEquivCongr hQ_eq.symm).toRingHom.toMonoidHom u⁻¹ := rfl
      rw [he_eq]
      by_cases hcond_u : (r₁ : ZMod Q) = (ε : ZMod Q) * (f₁ : ZMod Q) * (u : ZMod Q)
      · rw [ite_eq_left hcond_u, ite_eq_left ((hiff_u u).mp hcond_u)]
        refine congrArg (𝓕 A₁ ((r₁ : ℝ) / (Q : ℝ)) * ·) ?_
        have hch_eq :
            ZMod.stdAddChar (((-(ε * ((f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod Q) * (↑u⁻¹ : ZMod Q)) =
            ZMod.stdAddChar (((-(ε * ((f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (g * Q₀)) *
              (Units.map (ZMod.ringEquivCongr hQ_eq.symm).toRingHom.toMonoidHom u⁻¹ : ZMod (g * Q₀))) := by
          have hval : (Units.map (ZMod.ringEquivCongr hQ_eq.symm).toRingHom.toMonoidHom u⁻¹ : ZMod (g * Q₀)) =
              (((↑u⁻¹ : ZMod Q).val : ℕ) : ZMod (g * Q₀)) := by
            change ZMod.ringEquivCongr hQ_eq.symm (↑u⁻¹ : ZMod Q) = _
            conv_lhs => rw [← ZMod.natCast_zmod_val (↑u⁻¹ : ZMod Q)]
            rw [map_natCast]
          rw [hval]
          have h1 : ((-(ε * ((f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod Q) * (↑u⁻¹ : ZMod Q) =
              ((-(ε * ((f₂ * m₂ : ℕ) : ℤ)) * ((↑u⁻¹ : ZMod Q).val : ℤ) : ℤ) : ZMod Q) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          have h2 : ((-(ε * ((f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (g * Q₀)) * (((↑u⁻¹ : ZMod Q).val : ℕ) : ZMod (g * Q₀)) =
              ((-(ε * ((f₂ * m₂ : ℕ) : ℤ)) * ((↑u⁻¹ : ZMod Q).val : ℤ) : ℤ) : ZMod (g * Q₀)) := by
            push_cast; rfl
          rw [h1, h2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
          congr 2; exact_mod_cast hQ_eq.symm
        exact hch_eq
      · rw [ite_eq_right hcond_u, ite_eq_right (mt (hiff_u u).mpr hcond_u)]
    rw [hfactor_F, unitFiberSum v₀ (-(ε * ((f₂ * m₂ : ℕ) : ℤ)))]
    refine congrArg (𝓕 A₁ ((r₁ : ℝ) / (Q : ℝ)) * ·) ?_
    refine Finset.sum_congr rfl fun d hd_mem => ?_
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_mem
    have hd_dvd : d ∣ g := Nat.dvd_of_mem_divisors hd_mem
    let h_g := g / d
    have hg_eq : d * h_g = g := Nat.mul_div_cancel' hd_dvd
    have hhg_pos : 0 < h_g := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hg_eq; omega
    have hdvd_iff : ((h_g : ℤ) ∣ -(ε * ((f₂ * m₂ : ℕ) : ℤ))) ↔ h_g ∣ (f₂ * m₂) := by
      constructor
      · intro h
        have h1 : (h_g : ℤ) ∣ ((f₂ * m₂ : ℕ) : ℤ) := by
          have := dvd_mul_of_dvd_right (dvd_neg.mp h) ε
          rwa [← mul_assoc, hε_sq, one_mul] at this
        exact Int.natCast_dvd_natCast.mp h1
      · intro h
        exact dvd_neg.mpr (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h) ε)
    by_cases hcond : d.Coprime Q₀ ∧ h_g ∣ (f₂ * m₂)
    · have hcond' : d.Coprime Q₀ ∧ ((g / d : ℕ) : ℤ) ∣ -(ε * ((f₂ * m₂ : ℕ) : ℤ)) :=
        ⟨hcond.1, hdvd_iff.mpr hcond.2⟩
      have hcond_full : d ∣ g ∧ d.Coprime Q₀ ∧ h_g ∣ (f₂ * m₂) := ⟨hd_dvd, hcond.1, hcond.2⟩
      rw [dite_eq_left hcond', dite_eq_left hcond_full]
      -- Apply `stdAddChar_reciprocity_signed` to `m := -(((f₂ * m₂) / h_g) * f₁')` and `r := r₁ / h_g = d * r₁'`!
      let r_tilde : ℤ := r₁ / (h_g : ℤ)
      have hhg_r : (h_g : ℤ) ∣ r₁ := dvd_trans (Int.natCast_dvd_natCast.mpr ⟨d, by rw [mul_comm, hg_eq]⟩) hg_r
      have hrt_eq : r_tilde = (d : ℤ) * r₁' := by
        have h1 : (h_g : ℤ) * r_tilde = (h_g : ℤ) * ((d : ℤ) * r₁') := by
          rw [Int.mul_ediv_cancel' hhg_r]
          have hgd : (h_g : ℤ) * (d : ℤ) = (g : ℤ) := by exact_mod_cast (mul_comm h_g d).trans hg_eq
          rw [← mul_assoc, hgd, hr₁_eq]
        exact mul_left_cancel₀ (by exact_mod_cast hhg_pos.ne') h1
      have hrt_ne : r_tilde ≠ 0 := by
        rw [hrt_eq]; exact mul_ne_zero (by exact_mod_cast hd_pos.ne') hr₁'_ne
      have hrt_sign : r_tilde.sign = r₁.sign := by
        have h1 : (h_g : ℤ) * r_tilde = r₁ := Int.mul_ediv_cancel' hhg_r
        have hhg_Z : (0 : ℤ) < (h_g : ℤ) := by exact_mod_cast hhg_pos
        rw [← h1, Int.sign_mul, Int.sign_eq_one_of_pos hhg_Z, one_mul]
      have hrt_cop : Q₀.Coprime r_tilde.natAbs := by
        rw [hrt_eq, Int.natAbs_mul, Int.natAbs_natCast]
        exact hcond.1.symm.mul_right hcop_r'.symm
      have hdiv_eq : -(ε * ((f₂ * m₂ : ℕ) : ℤ)) / (h_g : ℤ) = -(ε * (((f₂ * m₂) / h_g : ℕ) : ℤ)) := by
        have hmul : (h_g : ℤ) * (-(ε * (((f₂ * m₂) / h_g : ℕ) : ℤ))) = -(ε * ((f₂ * m₂ : ℕ) : ℤ)) := by
          have : (h_g : ℤ) * (((f₂ * m₂) / h_g : ℕ) : ℤ) = ((f₂ * m₂ : ℕ) : ℤ) := by
            exact_mod_cast Nat.mul_div_cancel' hcond.2
          linear_combination -ε * this
        rw [← hmul, Int.mul_ediv_cancel_left _ (by exact_mod_cast hhg_pos.ne')]
      have harg_Q0 :
          (((-(ε * ((f₂ * m₂ : ℕ) : ℤ)) / ((g / d : ℕ) : ℤ) : ℤ) : ZMod Q₀) *
            (((ZMod.unitOfCoprime d hcond.1)⁻¹ : (ZMod Q₀)ˣ) : ZMod Q₀) * (v₀ : ZMod Q₀)) =
          (((-((((f₂ * m₂) / h_g : ℕ) : ℤ) * (f₁' : ℤ)) : ℤ) : ZMod Q₀) * (r_tilde : ZMod Q₀)⁻¹) := by
        have h1 : (-(ε * ((f₂ * m₂ : ℕ) : ℤ)) / ((g / d : ℕ) : ℤ) : ℤ) = -(ε * (((f₂ * m₂) / h_g : ℕ) : ℤ)) :=
          hdiv_eq
        rw [h1]
        let u_d : (ZMod Q₀)ˣ := ZMod.unitOfCoprime d hcond.1
        have hrt_cast : (r_tilde : ZMod Q₀) = ((u_d * u_r₁' : (ZMod Q₀)ˣ) : ZMod Q₀) := by
          rw [hrt_eq, Int.cast_mul, Int.cast_natCast, Units.val_mul, ZMod.coe_unitOfCoprime, hu_r₁']
        have hrt_inv : (r_tilde : ZMod Q₀)⁻¹ = (↑u_d⁻¹ : ZMod Q₀) * (↑u_r₁'⁻¹ : ZMod Q₀) := by
          rw [hrt_cast, ZMod.inv_coe_unit, mul_inv_rev, Units.val_mul, mul_comm]
        rw [hrt_inv]
        have hv0_val : (v₀ : ZMod Q₀) = (ε : ZMod Q₀) * (f₁' : ZMod Q₀) * (↑u_r₁'⁻¹ : ZMod Q₀) := by
          unfold v₀; rw [Units.val_mul, Units.val_mul, hu_ε, ZMod.coe_unitOfCoprime]
        rw [hv0_val]
        have hε_cast : (ε : ZMod Q₀) * (ε : ZMod Q₀) = 1 := by rw [← Int.cast_mul, hε_sq, Int.cast_one]
        rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast, Int.cast_neg, Int.cast_mul, Int.cast_natCast,
          Int.cast_natCast, ← neg_mul]
        change -(ε : ZMod Q₀) * (((f₂ * m₂) / h_g : ℕ) : ZMod Q₀) * (↑u_d⁻¹ : ZMod Q₀) *
              ((ε : ZMod Q₀) * (f₁' : ZMod Q₀) * (↑u_r₁'⁻¹ : ZMod Q₀)) =
            -((((f₂ * m₂) / h_g : ℕ) : ZMod Q₀) * (f₁' : ZMod Q₀)) *
              ((↑u_d⁻¹ : ZMod Q₀) * (↑u_r₁'⁻¹ : ZMod Q₀))
        calc -(ε : ZMod Q₀) * (((f₂ * m₂) / h_g : ℕ) : ZMod Q₀) * (↑u_d⁻¹ : ZMod Q₀) *
              ((ε : ZMod Q₀) * (f₁' : ZMod Q₀) * (↑u_r₁'⁻¹ : ZMod Q₀))
            = -((ε : ZMod Q₀) * (ε : ZMod Q₀)) * (((f₂ * m₂) / h_g : ℕ) : ZMod Q₀) * (f₁' : ZMod Q₀) *
              ((↑u_d⁻¹ : ZMod Q₀) * (↑u_r₁'⁻¹ : ZMod Q₀)) := by ring
          _ = -1 * (((f₂ * m₂) / h_g : ℕ) : ZMod Q₀) * (f₁' : ZMod Q₀) *
              ((↑u_d⁻¹ : ZMod Q₀) * (↑u_r₁'⁻¹ : ZMod Q₀)) := by rw [hε_cast]
          _ = -((((f₂ * m₂) / h_g : ℕ) : ZMod Q₀) * (f₁' : ZMod Q₀)) *
              ((↑u_d⁻¹ : ZMod Q₀) * (↑u_r₁'⁻¹ : ZMod Q₀)) := by ring
      rw [harg_Q0, stdAddChar_reciprocity_signed hrt_ne hrt_cop (-((((f₂ * m₂) / h_g : ℕ) : ℤ) * (f₁' : ℤ)))]
      have hsign_arg : -(-((((f₂ * m₂) / h_g : ℕ) : ℤ) * (f₁' : ℤ)) * r_tilde.sign) =
          (((f₂ * m₂) / h_g : ℕ) : ℤ) * (f₁' : ℤ) * r₁.sign := by
        rw [hrt_sign]; ring
      rw [← mul_assoc]
      refine congrArg₂ (· * ·) ?_ ?_
      · rw [mul_assoc, mul_assoc]; refine congrArg (_ * ·) ?_
        refine congrArg (_ * ·) ?_
        rw [hsign_arg]
      · congr 1
        have hreal : ((-((((f₂ * m₂) / h_g : ℕ) : ℤ) * (f₁' : ℤ)) : ℤ) : ℝ) / ((r_tilde : ℝ) * (Q₀ : ℝ)) =
            -((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((r₁ : ℝ) * (Q : ℝ)) := by
          have h1 : (h_g : ℝ) * (r_tilde : ℝ) = (r₁ : ℝ) := by exact_mod_cast Int.mul_ediv_cancel' hhg_r
          have h2 : (h_g : ℝ) * (((f₂ * m₂) / h_g : ℕ) : ℝ) = (f₂ : ℝ) * (m₂ : ℝ) := by
            exact_mod_cast Nat.mul_div_cancel' hcond.2
          have h3 : (g : ℝ) * (f₁' : ℝ) = (f₁ : ℝ) := by exact_mod_cast hf₁_eq
          have h4 : (g : ℝ) * (Q₀ : ℝ) = (Q : ℝ) := by exact_mod_cast hQ_eq
          have hhgR : (0 : ℝ) < (h_g : ℝ) := by exact_mod_cast hhg_pos
          have hrtR : (r_tilde : ℝ) ≠ 0 := by exact_mod_cast hrt_ne
          have hr1R : (r₁ : ℝ) ≠ 0 := by exact_mod_cast hr₁
          have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
          have hQ0R : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ0_pos
          rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
            div_eq_div_iff (mul_ne_zero hrtR hQ0R.ne') (mul_ne_zero hr1R hQ_R.ne')]
          have : -(((f₂ * m₂) / h_g : ℕ) : ℝ) * (f₁' : ℝ) * ((h_g : ℝ) * (r_tilde : ℝ) * ((g : ℝ) * (Q₀ : ℝ))) =
              -((g : ℝ) * (f₁' : ℝ) * ((h_g : ℝ) * (((f₂ * m₂) / h_g : ℕ) : ℝ))) * ((r_tilde : ℝ) * (Q₀ : ℝ)) := by ring
          rw [h1, h4, h3, h2] at this
          linarith
        have hc := congrArg (fun r : ℝ => (2 * ↑Real.pi * Complex.I : ℂ) * (r : ℂ)) hreal
        simpa using hc
    · have hnot' : ¬ (d.Coprime Q₀ ∧ ((g / d : ℕ) : ℤ) ∣ -(ε * ((f₂ * m₂ : ℕ) : ℤ))) :=
        fun h => hcond ⟨h.1, hdvd_iff.mp h.2⟩
      have hnot_full : ¬ (d ∣ g ∧ d.Coprime Q₀ ∧ h_g ∣ (f₂ * m₂)) := fun h => hcond ⟨h.2.1, h.2.2⟩
      rw [dite_eq_right hnot', dite_eq_right hnot_full]
  · rw [dite_eq_right hdiv]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [ite_eq_right]
    intro hmod
    apply hdiv
    have hQ_dvd : (Q : ℤ) ∣ (r₁ - ε * (f₁ : ℤ) * ((u : ZMod Q).val : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
        push_cast; rw [ZMod.natCast_zmod_val, hmod, sub_self])
    have hg_r : (g : ℤ) ∣ r₁ := by
      have hg_diff : (g : ℤ) ∣ (r₁ - ε * (f₁ : ℤ) * ((u : ZMod Q).val : ℤ)) :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hg_Q) hQ_dvd
      have hg_rhs : (g : ℤ) ∣ ε * (f₁ : ℤ) * ((u : ZMod Q).val : ℤ) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hg_f₁) ε) _
      have := dvd_add hg_diff hg_rhs
      rwa [sub_add_cancel] at this
    refine ⟨hg_r, ?_⟩
    let r₁' := r₁ / (g : ℤ)
    have hr₁_eq : (g : ℤ) * r₁' = r₁ := Int.mul_ediv_cancel' hg_r
    have hQ0_dvd : (Q₀ : ℤ) ∣ (r₁' - ε * (f₁' : ℤ) * ((u : ZMod Q).val : ℤ)) := by
      have hmul : (g : ℤ) * (Q₀ : ℤ) ∣ (g : ℤ) * (r₁' - ε * (f₁' : ℤ) * ((u : ZMod Q).val : ℤ)) := by
        have h1' : (g : ℤ) * (Q₀ : ℤ) = (Q : ℤ) := by exact_mod_cast hQ_eq
        have h2' : (g : ℤ) * (r₁' - ε * (f₁' : ℤ) * ((u : ZMod Q).val : ℤ)) =
            r₁ - ε * (f₁ : ℤ) * ((u : ZMod Q).val : ℤ) := by
          have hf : (g : ℤ) * (f₁' : ℤ) = (f₁ : ℤ) := by exact_mod_cast hf₁_eq
          linear_combination hr₁_eq - ε * ((u : ZMod Q).val : ℤ) * hf
        rw [h1', h2']; exact hQ_dvd
      exact (mul_dvd_mul_iff_left (by exact_mod_cast hg_pos.ne')).mp hmul
    have hmod_Q0 : (r₁' : ZMod Q₀) = (ε : ZMod Q₀) * (f₁' : ZMod Q₀) * (((u : ZMod Q).val : ℕ) : ZMod Q₀) := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hQ0_dvd
      push_cast at hz; exact sub_eq_zero.mp hz
    have hu_cop : ((u : ZMod Q).val).Coprime Q₀ := by
      have huQ : ((u : ZMod Q).val).Coprime Q :=
        (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
      exact huQ.coprime_dvd_right ⟨g, by rw [mul_comm, hQ_eq]⟩
    have hr₁'_unit : IsUnit (r₁' : ZMod Q₀) := by
      rw [hmod_Q0]
      have hε_u : IsUnit (ε : ZMod Q₀) := by
        rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hε with h | h
        · rw [h, Int.cast_one]; exact isUnit_one
        · rw [h, Int.cast_neg, Int.cast_one]; exact isUnit_one.neg
      exact (hε_u.mul (ZMod.unitOfCoprime f₁' hcop_f₁').isUnit).mul (ZMod.unitOfCoprime _ hu_cop).isUnit
    have hna_unit : IsUnit (r₁'.natAbs : ZMod Q₀) := by
      by_cases h0 : r₁' = 0
      · rw [h0] at hr₁_eq; rw [mul_zero] at hr₁_eq; exact absurd hr₁_eq.symm hr₁
      · have hsign : (r₁'.natAbs : ZMod Q₀) = (r₁'.sign : ZMod Q₀) * (r₁' : ZMod Q₀) := by
          have hz : (r₁'.natAbs : ℤ) = r₁'.sign * r₁' := by
            rcases int_sign_cases' h0 with hs | hs
            · rw [hs, one_mul]; exact Int.natAbs_of_nonneg (Int.sign_eq_one_iff_pos.mp hs).le
            · rw [hs, neg_one_mul]; exact Int.ofNat_natAbs_of_nonpos (Int.sign_eq_neg_one_iff_neg.mp hs).le
          rw [← Int.cast_natCast r₁'.natAbs, hz, Int.cast_mul]
        rw [hsign]
        rcases int_sign_cases' h0 with hs | hs
        · rw [hs, Int.cast_one, one_mul]; exact hr₁'_unit
        · rw [hs, Int.cast_neg, Int.cast_one, neg_one_mul]; exact hr₁'_unit.neg
    exact (ZMod.isUnit_iff_coprime _ _).mp hna_unit

/-! ### 3. General `rpow`, divisor, and dyadic tail sums -/

theorem sum_rpow_neg_Icc_le {p : ℝ} (hp : 1 < p) (K N : ℕ) (hK : 1 ≤ K) :
    (∑ k ∈ Finset.Icc (K + 1) N, (k : ℝ) ^ (-p)) ≤ (K : ℝ) ^ (1 - p) / (p - 1) := by
  have hp_pos : 0 < p - 1 := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hK
  by_cases hle : K + 1 ≤ N
  · have hstep (k : ℕ) (hk : k ∈ Finset.Icc (K + 1) N) :
        (k : ℝ) ^ (-p) ≤ ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), x ^ (-p) := by
      have hk1 : K + 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
      have hle_k : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by linarith
      have hint_l : IntervalIntegrable (fun _ : ℝ => (k : ℝ) ^ (-p)) volume ((k - 1 : ℕ) : ℝ) (k : ℝ) :=
        intervalIntegrable_const
      have hint_r : IntervalIntegrable (fun x : ℝ => x ^ (-p)) volume ((k - 1 : ℕ) : ℝ) (k : ℝ) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hle_k]
        exact continuousOn_id.rpow_const fun x hx => Or.inl (lt_of_lt_of_le hkm1_pos hx.1).ne'
      have hmono : (∫ _x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), (k : ℝ) ^ (-p)) ≤
          ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), x ^ (-p) := by
        refine intervalIntegral.integral_mono_on hle_k hint_l hint_r fun x hx => ?_
        have hx_pos : 0 < x := lt_of_lt_of_le hkm1_pos hx.1
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hx_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos p) (Real.rpow_le_rpow hx_pos.le hx.2 (by linarith))
      have hsub1 : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by linarith
      simpa [hsub1] using hmono
    refine (Finset.sum_le_sum hstep).trans ?_
    have htele :
        (∑ k ∈ Finset.Icc (K + 1) N, ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), x ^ (-p)) =
          ∫ x in (K : ℝ)..(N : ℝ), x ^ (-p) := by
      have hbij :
          (∑ k ∈ Finset.Icc (K + 1) N, ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), x ^ (-p)) =
            ∑ m ∈ Finset.range (N - K), ∫ x in (((K + m : ℕ) : ℝ))..(((K + m + 1 : ℕ) : ℝ)), x ^ (-p) := by
        refine Finset.sum_bij (fun k _ => k - (K + 1)) ?_ ?_ ?_ ?_
        · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb hab
          have ha1 := (Finset.mem_Icc.mp ha).1; have hb1 := (Finset.mem_Icc.mp hb).1; omega
        · intro m hm; rw [Finset.mem_range] at hm
          exact ⟨K + 1 + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          have hk1 := (Finset.mem_Icc.mp hk).1
          have h1 : K + (k - (K + 1)) = k - 1 := by omega
          rw [h1, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      rw [hbij]
      have hgen : ∀ n : ℕ,
          (∑ m ∈ Finset.range n, ∫ x in (((K + m : ℕ) : ℝ))..(((K + m + 1 : ℕ) : ℝ)), x ^ (-p)) =
            ∫ x in (K : ℝ)..(((K + n : ℕ) : ℝ)), x ^ (-p) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          have hint1 : IntervalIntegrable (fun x : ℝ => x ^ (-p)) volume (K : ℝ) ((K + n : ℕ) : ℝ) := by
            refine ContinuousOn.intervalIntegrable ?_
            rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_add_right K n)]
            exact continuousOn_id.rpow_const fun x hx => Or.inl (lt_of_lt_of_le hK_pos hx.1).ne'
          have hint2 : IntervalIntegrable (fun x : ℝ => x ^ (-p)) volume ((K + n : ℕ) : ℝ) ((K + n + 1 : ℕ) : ℝ) := by
            refine ContinuousOn.intervalIntegrable ?_
            rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ (K + n))]
            exact continuousOn_id.rpow_const fun x hx =>
              Or.inl (lt_of_lt_of_le (lt_of_lt_of_le hK_pos (by exact_mod_cast Nat.le_add_right K n)) hx.1).ne'
          exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      rw [hgen (N - K), show K + (N - K) = N by omega]
    rw [htele]
    have hnot0 : (0 : ℝ) ∉ Set.uIcc (K : ℝ) (N : ℝ) := by
      rw [Set.uIcc_of_le (by exact_mod_cast (by omega : K ≤ N))]
      intro h0; linarith [h0.1]
    rw [integral_rpow (Or.inr ⟨by linarith, hnot0⟩)]
    have hN_nn : 0 ≤ (N : ℝ) ^ (-p + 1) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hsub : ((N : ℝ) ^ (-p + 1) - (K : ℝ) ^ (-p + 1)) / (-p + 1) =
        ((K : ℝ) ^ (1 - p) - (N : ℝ) ^ (1 - p)) / (p - 1) := by
      rw [show (-p + 1 : ℝ) = 1 - p by ring]
      field_simp [hp_pos.ne', (show (1 - p : ℝ) ≠ 0 by linarith)]; ring
    rw [hsub]
    have hN1 : 0 ≤ (N : ℝ) ^ (1 - p) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    exact div_le_div_of_nonneg_right (by linarith) hp_pos.le
  · have hempty : Finset.Icc (K + 1) N = ∅ := Finset.Icc_eq_empty hle
    rw [hempty, Finset.sum_empty]; positivity

theorem tsum_inv_one_add_rpow_ne_zero {p A : ℝ} (hp : 1 < p) (hA : 0 < A) :
    (∑' m : ℤ, if m = 0 then (0 : ℝ) else (1 + A * |(m : ℝ)|) ^ (-p)) ≤
      2 * (2 + 2 ^ p / (p - 1)) / A := by
  have hp_pos : 0 < p - 1 := by linarith
  have hpos_summ : Summable (fun m : ℕ => (1 + A * ((m + 1 : ℕ) : ℝ)) ^ (-p)) := by
    have hbase : Summable (fun m : ℕ => A ^ (-p) * (((m + 1 : ℕ) : ℝ)) ^ (-p)) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-p)) := by
        simpa [Real.rpow_neg (Nat.cast_nonneg _)] using Real.summable_nat_rpow_inv.mpr hp
      exact (h1.comp_injective Nat.succ_injective).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hbase
    have h1 : A * ((m + 1 : ℕ) : ℝ) ≤ 1 + A * ((m + 1 : ℕ) : ℝ) := by linarith
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    rw [Real.rpow_neg (by positivity), ← Real.mul_rpow hA.le hm_pos.le, Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) p) (Real.rpow_le_rpow (by positivity) h1 (by linarith))
  have hpos_bd : (∑' m : ℕ, (1 + A * ((m + 1 : ℕ) : ℝ)) ^ (-p)) ≤ (2 + 2 ^ p / (p - 1)) / A := by
    by_cases hA1 : 1 ≤ A
    · refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) fun N => ?_
      have hterm (m : ℕ) : (1 + A * ((m + 1 : ℕ) : ℝ)) ^ (-p) ≤ A⁻¹ * (((m + 1 : ℕ) : ℝ)) ^ (-p) := by
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have h1 : A * ((m + 1 : ℕ) : ℝ) ≤ 1 + A * ((m + 1 : ℕ) : ℝ) := by linarith
        have hAp : A ≤ A ^ p := by
          calc A = A ^ (1 : ℝ) := (Real.rpow_one A).symm
            _ ≤ A ^ p := Real.rpow_le_rpow_of_exponent_le hA1 hp.le
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hm_pos.le]
        calc ((1 + A * ((m + 1 : ℕ) : ℝ)) ^ p)⁻¹
            ≤ ((A * ((m + 1 : ℕ) : ℝ)) ^ p)⁻¹ :=
              inv_anti₀ (Real.rpow_pos_of_pos (by positivity) p) (Real.rpow_le_rpow (by positivity) h1 (by linarith))
          _ = (A ^ p)⁻¹ * ((((m + 1 : ℕ) : ℝ)) ^ p)⁻¹ := by rw [Real.mul_rpow hA.le hm_pos.le, mul_inv]
          _ ≤ A⁻¹ * ((((m + 1 : ℕ) : ℝ)) ^ p)⁻¹ := by gcongr
      refine (Finset.sum_le_sum fun m _ => hterm m).trans ?_
      rw [← Finset.mul_sum]
      have hsum_le : (∑ m ∈ Finset.range N, (((m + 1 : ℕ) : ℝ)) ^ (-p)) ≤ 1 + 1 / (p - 1) := by
        cases N with
        | zero => simp; positivity
        | succ k =>
          have heq : (∑ m ∈ Finset.range (k + 1), (((m + 1 : ℕ) : ℝ)) ^ (-p)) =
              1 + ∑ m ∈ Finset.Icc 2 (k + 1), (m : ℝ) ^ (-p) := by
            rw [Finset.sum_range_succ', add_comm]
            have h0 : (((0 + 1 : ℕ) : ℝ)) ^ (-p) = 1 := by simp
            rw [h0]
            congr 1
            refine Finset.sum_bij (fun m _ => m + 2) ?_ ?_ ?_ ?_
            · intro m hm; rw [Finset.mem_range] at hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            · intro a _ b _ hab; omega
            · intro m hm; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
              exact ⟨m - 2, Finset.mem_range.mpr (by omega), by omega⟩
            · intro m _; rfl
          rw [heq]
          have htail := sum_rpow_neg_Icc_le hp 1 (k + 1) le_rfl
          simp only [Nat.cast_one, Real.one_rpow] at htail
          linarith
      have h2p : (1 : ℝ) ≤ 2 ^ p := Real.one_le_rpow (by norm_num) (by linarith)
      have hcomb : 1 + 1 / (p - 1) ≤ 2 + 2 ^ p / (p - 1) := by
        have : 1 / (p - 1) ≤ 2 ^ p / (p - 1) := div_le_div_of_nonneg_right h2p hp_pos.le
        linarith
      calc A⁻¹ * (∑ m ∈ Finset.range N, (((m + 1 : ℕ) : ℝ)) ^ (-p))
          ≤ A⁻¹ * (2 + 2 ^ p / (p - 1)) := by gcongr; exact hsum_le.trans hcomb
        _ = (2 + 2 ^ p / (p - 1)) / A := by rw [div_eq_mul_inv (2 + 2 ^ p / (p - 1)) A, mul_comm]
    · push Not at hA1
      set K : ℕ := ⌊A⁻¹⌋₊
      have hK_pos : 1 ≤ K := Nat.le_floor (by rw [Nat.cast_one, one_le_inv₀ hA]; exact hA1.le)
      have hK_le : (K : ℝ) ≤ A⁻¹ := Nat.floor_le (by positivity)
      have hK_gt : A⁻¹ < (K : ℝ) + 1 := Nat.lt_floor_add_one A⁻¹
      have hK_half : A⁻¹ / 2 ≤ (K : ℝ) := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
        linarith
      refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) fun N => ?_
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun m => m < K)]
      have hpart1 : (∑ m ∈ (Finset.range N).filter (fun m => m < K), (1 + A * ((m + 1 : ℕ) : ℝ)) ^ (-p)) ≤ A⁻¹ := by
        have h1 : ∀ m ∈ (Finset.range N).filter (fun m => m < K), (1 + A * ((m + 1 : ℕ) : ℝ)) ^ (-p) ≤ 1 := by
          intro m _
          rw [Real.rpow_neg (by positivity)]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [show 0 ≤ A * ((m + 1 : ℕ) : ℝ) by positivity]) (by linarith))
        refine (Finset.sum_le_sum h1).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsub : (Finset.range N).filter (fun m => m < K) ⊆ Finset.range K := fun m hm =>
          Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
        exact ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans_eq (by simp)).trans hK_le
      have hpart2 :
          (∑ m ∈ (Finset.range N).filter (fun m => ¬ m < K), (1 + A * ((m + 1 : ℕ) : ℝ)) ^ (-p)) ≤
            2 ^ p / (p - 1) * A⁻¹ := by
        have hterm (m : ℕ) : (1 + A * ((m + 1 : ℕ) : ℝ)) ^ (-p) ≤ A ^ (-p) * (((m + 1 : ℕ) : ℝ)) ^ (-p) := by
          have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          rw [Real.rpow_neg (by positivity), ← Real.mul_rpow hA.le hm_pos.le, Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) p) (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
        refine (Finset.sum_le_sum fun m _ => hterm m).trans ?_
        rw [← Finset.mul_sum]
        have hbij :
            (∑ m ∈ (Finset.range N).filter (fun m => ¬ m < K), (((m + 1 : ℕ) : ℝ)) ^ (-p)) ≤
              ∑ k ∈ Finset.Icc (K + 1) N, (k : ℝ) ^ (-p) := by
          have heq :
              (∑ m ∈ (Finset.range N).filter (fun m => ¬ m < K), (((m + 1 : ℕ) : ℝ)) ^ (-p)) =
                ∑ k ∈ ((Finset.range N).filter (fun m => ¬ m < K)).image (fun m : ℕ => m + 1), (k : ℝ) ^ (-p) :=
            (Finset.sum_image (f := fun k : ℕ => (k : ℝ) ^ (-p)) (g := fun m : ℕ => m + 1)
              fun a _ b _ hab => by dsimp only at hab; omega).symm
          rw [heq]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => by positivity)
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
          have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
          have h2 := (Finset.mem_filter.mp hm).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have htail := (hbij.trans (sum_rpow_neg_Icc_le hp K N hK_pos))
        have hK_pow : (K : ℝ) ^ (1 - p) ≤ (A⁻¹ / 2) ^ (1 - p) := by
          rw [show (1 - p : ℝ) = -(p - 1) by ring, Real.rpow_neg (Nat.cast_nonneg K),
            Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) (p - 1))
            (Real.rpow_le_rpow (by positivity) hK_half hp_pos.le)
        have hsimpl : A ^ (-p) * ((A⁻¹ / 2) ^ (1 - p) / (p - 1)) = 2 ^ (p - 1) / (p - 1) * A⁻¹ := by
          rw [div_eq_mul_inv (A⁻¹) 2, Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow hA.le, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_neg hA.le, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            show -(1 - p) = p - 1 by ring]
          have hAp : A ^ (-p) * A ^ (p - 1) = A⁻¹ := by
            rw [← Real.rpow_add hA, show -p + (p - 1) = -1 by ring, Real.rpow_neg_one]
          calc A ^ (-p) * (A ^ (p - 1) * 2 ^ (p - 1) / (p - 1))
              = (A ^ (-p) * A ^ (p - 1)) * (2 ^ (p - 1) / (p - 1)) := by ring
            _ = A⁻¹ * (2 ^ (p - 1) / (p - 1)) := by rw [hAp]
            _ = 2 ^ (p - 1) / (p - 1) * A⁻¹ := by ring
        have h2le : (2 : ℝ) ^ (p - 1) ≤ (2 : ℝ) ^ p :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        calc A ^ (-p) * ∑ m ∈ (Finset.range N).filter (fun m => ¬ m < K), (((m + 1 : ℕ) : ℝ)) ^ (-p)
            ≤ A ^ (-p) * ((K : ℝ) ^ (1 - p) / (p - 1)) := by gcongr
          _ ≤ A ^ (-p) * ((A⁻¹ / 2) ^ (1 - p) / (p - 1)) := by gcongr
          _ = 2 ^ (p - 1) / (p - 1) * A⁻¹ := hsimpl
          _ ≤ 2 ^ p / (p - 1) * A⁻¹ := by gcongr
      calc (∑ m ∈ (Finset.range N).filter (fun m => m < K), (1 + A * ((m + 1 : ℕ) : ℝ)) ^ (-p)) +
            (∑ m ∈ (Finset.range N).filter (fun m => ¬ m < K), (1 + A * ((m + 1 : ℕ) : ℝ)) ^ (-p))
          ≤ A⁻¹ + 2 ^ p / (p - 1) * A⁻¹ := add_le_add hpart1 hpart2
        _ ≤ (2 + 2 ^ p / (p - 1)) / A := by
            have h1 : A⁻¹ + 2 ^ p / (p - 1) * A⁻¹ ≤ (2 + 2 ^ p / (p - 1)) * A⁻¹ := by nlinarith [inv_pos.mpr hA]
            rwa [← div_eq_mul_inv] at h1
  have hsplit_z :
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else (1 + A * |(m : ℝ)|) ^ (-p)) =
        (∑' m : ℕ, (1 + A * ((m + 1 : ℕ) : ℝ)) ^ (-p)) +
          ∑' m : ℕ, (1 + A * ((m + 1 : ℕ) : ℝ)) ^ (-p) := by
    let F : ℤ → ℝ := fun m => if m = 0 then (0 : ℝ) else (1 + A * |(m : ℝ)|) ^ (-p)
    have hpos_eq : ∀ m : ℕ, F ((m + 1 : ℕ) : ℤ) = (1 + A * ((m + 1 : ℕ) : ℝ)) ^ (-p) := fun m => by
      dsimp only [F]
      have hne : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [ite_eq_right hne, Int.cast_natCast, abs_of_pos (by positivity)]
    have hneg_eq : ∀ m : ℕ, F (-(m + 1 : ℤ)) = (1 + A * ((m + 1 : ℕ) : ℝ)) ^ (-p) := fun m => by
      dsimp only [F]
      have hne : (-(m + 1 : ℤ)) ≠ 0 := by omega
      rw [ite_eq_right hne, Int.cast_neg, abs_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
        abs_of_pos (by positivity), Nat.cast_add, Nat.cast_one]
    have hs_pos : Summable (fun m : ℕ => F (m : ℤ)) := by
      rw [← summable_nat_add_iff 1]
      exact hpos_summ.congr fun m => (hpos_eq m).symm
    have hs_neg : Summable (fun m : ℕ => F (-(m + 1 : ℤ))) :=
      hpos_summ.congr fun m => (hneg_eq m).symm
    change (∑' m : ℤ, F m) = _
    rw [tsum_of_nat_of_neg_add_one hs_pos hs_neg]
    congr 1
    · rw [hs_pos.tsum_eq_zero_add]
      have hF0 : F 0 = 0 := by simp [F]
      rw [Nat.cast_zero, hF0, zero_add]
      exact tsum_congr hpos_eq
    · exact tsum_congr hneg_eq
  rw [hsplit_z]
  have h2eq : (2 + 2 ^ p / (p - 1)) / A + (2 + 2 ^ p / (p - 1)) / A = 2 * (2 + 2 ^ p / (p - 1)) / A := by ring
  linarith

theorem rpow_mul_inv_one_add_le {A x p η : ℝ} (hA : 0 < A) (hx : 0 ≤ x) (hη0 : 0 ≤ η) :
    x ^ η * (1 + A * x) ^ (-p) ≤ (max 1 A⁻¹) ^ η * (1 + A * x) ^ (-(p - η)) := by
  have hx_le : x ≤ max 1 A⁻¹ * (1 + A * x) := by
    by_cases hA1 : 1 ≤ A
    · have h1 : 1 ≤ max 1 A⁻¹ := le_max_left _ _
      have h2 : x ≤ 1 + A * x := by nlinarith
      nlinarith
    · have h1 : A⁻¹ ≤ max 1 A⁻¹ := le_max_right _ _
      have h2 : x = A⁻¹ * (A * x) := by field_simp [hA.ne']
      have h3 : A⁻¹ * (A * x) ≤ A⁻¹ * (1 + A * x) := by gcongr; linarith
      have h4 : A⁻¹ * (1 + A * x) ≤ max 1 A⁻¹ * (1 + A * x) := by gcongr
      linarith
  have hpow : x ^ η ≤ (max 1 A⁻¹) ^ η * (1 + A * x) ^ η := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow hx hx_le hη0
  calc x ^ η * (1 + A * x) ^ (-p)
      ≤ ((max 1 A⁻¹) ^ η * (1 + A * x) ^ η) * (1 + A * x) ^ (-p) := by gcongr
    _ = (max 1 A⁻¹) ^ η * ((1 + A * x) ^ η * (1 + A * x) ^ (-p)) := by ring
    _ = (max 1 A⁻¹) ^ η * (1 + A * x) ^ (-(p - η)) := by
        rw [← Real.rpow_add (by positivity), show η + (-p) = -(p - η) by ring]

theorem tsum_rpow_inv_one_add_ne_zero {p η A : ℝ} (hA : 0 < A) (hη0 : 0 ≤ η)
    (hpη : 5 / 4 ≤ p - η) (hp4 : p - η ≤ 4) :
    (∑' m : ℤ, if m = 0 then (0 : ℝ) else |(m : ℝ)| ^ η * (1 + A * |(m : ℝ)|) ^ (-p)) ≤
      132 * (max 1 A⁻¹) ^ η / A := by
  have hp1 : 1 < p - η := by linarith
  have hsumm_rhs : Summable (fun m : ℤ => if m = 0 then (0 : ℝ) else (1 + A * |(m : ℝ)|) ^ (-(p - η))) := by
    have hs := Real.summable_abs_int_rpow hp1
    refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => ?_) (hs.mul_left (A ^ (-(p - η))))
    by_cases hm : m = 0
    · rw [ite_eq_left hm]; positivity
    · rw [ite_eq_right hm]
      have hm_pos : 0 < |(m : ℝ)| := abs_pos.mpr (by exact_mod_cast hm)
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hA.le, Real.rpow_neg hm_pos.le, ← mul_inv,
        ← Real.mul_rpow hA.le hm_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) (p - η))
        (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
  have hle_pt (m : ℤ) :
      (if m = 0 then (0 : ℝ) else |(m : ℝ)| ^ η * (1 + A * |(m : ℝ)|) ^ (-p)) ≤
        (max 1 A⁻¹) ^ η * (if m = 0 then (0 : ℝ) else (1 + A * |(m : ℝ)|) ^ (-(p - η))) := by
    by_cases hm : m = 0
    · simp [hm]
    · rw [ite_eq_right hm, ite_eq_right hm]
      exact rpow_mul_inv_one_add_le hA (abs_nonneg _) hη0
  have hsumm_lhs : Summable (fun m : ℤ => if m = 0 then (0 : ℝ) else |(m : ℝ)| ^ η * (1 + A * |(m : ℝ)|) ^ (-p)) :=
    Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) hle_pt (hsumm_rhs.mul_left _)
  refine (hsumm_lhs.tsum_le_tsum hle_pt (hsumm_rhs.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have hbd := tsum_inv_one_add_rpow_ne_zero hp1 hA
  have hconst : 2 * (2 + 2 ^ (p - η) / ((p - η) - 1)) ≤ 132 := by
    have h1 : (2 : ℝ) ^ (p - η) ≤ (2 : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp4
    have h2 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
    have h3 : (1 / 4 : ℝ) ≤ (p - η) - 1 := by linarith
    have h4 : 2 ^ (p - η) / ((p - η) - 1) ≤ 16 / (1 / 4) :=
      div_le_div₀ (by positivity) (h1.trans_eq h2) (by norm_num) h3
    linarith
  calc (max 1 A⁻¹) ^ η * ∑' m : ℤ, (if m = 0 then (0 : ℝ) else (1 + A * |(m : ℝ)|) ^ (-(p - η)))
      ≤ (max 1 A⁻¹) ^ η * (2 * (2 + 2 ^ (p - η) / ((p - η) - 1)) / A) := by gcongr
    _ ≤ (max 1 A⁻¹) ^ η * (132 / A) := by gcongr
    _ = 132 * (max 1 A⁻¹) ^ η / A := by ring

theorem tsum_gcd_mul_rpow_ne_zero {R : ℕ} {A : ℝ} (hR : 1 ≤ R) (hA : 0 < A) :
    (∑' l : ℤ, if l = 0 then (0 : ℝ) else (Nat.gcd R l.natAbs : ℝ) * (1 + A * |(l : ℝ)|) ^ (-(3 / 2 : ℝ))) ≤
      (R.divisors.card : ℝ) * (132 / A) := by
  have hpt (l : ℤ) :
      (if l = 0 then (0 : ℝ) else (Nat.gcd R l.natAbs : ℝ) * (1 + A * |(l : ℝ)|) ^ (-(3 / 2 : ℝ))) ≤
        ∑ e ∈ R.divisors, if l ≠ 0 ∧ (e : ℤ) ∣ l then (e : ℝ) * (1 + A * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) else 0 := by
    by_cases hl : l = 0
    · simp only [hl, ↓reduceIte, ne_eq, not_true_eq_false, false_and, Finset.sum_const_zero, le_refl]
    · rw [ite_eq_right hl]
      have hg_mem : Nat.gcd R l.natAbs ∈ R.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left R l.natAbs, (Nat.lt_of_lt_of_le Nat.zero_lt_one hR).ne'⟩
      have hle := Finset.single_le_sum
        (f := fun e : ℕ => if l ≠ 0 ∧ (e : ℤ) ∣ l then (e : ℝ) * (1 + A * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) else 0)
        (fun e _ => by split_ifs <;> positivity) hg_mem
      have hdvd : (Nat.gcd R l.natAbs : ℤ) ∣ l := Int.natCast_dvd.mpr (Nat.gcd_dvd_right R l.natAbs)
      rwa [ite_eq_left ⟨hl, hdvd⟩] at hle
  have hper_e (e : ℕ) (he : e ∈ R.divisors) :
      Summable (fun l : ℤ => if l ≠ 0 ∧ (e : ℤ) ∣ l then (e : ℝ) * (1 + A * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) else 0) ∧
      (∑' l : ℤ, if l ≠ 0 ∧ (e : ℤ) ∣ l then (e : ℝ) * (1 + A * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) else 0) ≤
        132 / A := by
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he
    have heR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
    let f_inj : ℤ → ℤ := fun m => (e : ℤ) * m
    have hinj : Function.Injective f_inj := fun a b h => mul_left_cancel₀ (by exact_mod_cast he_pos.ne') h
    have hcomp :
        (fun m : ℤ => if f_inj m ≠ 0 ∧ (e : ℤ) ∣ f_inj m then
            (e : ℝ) * (1 + A * |(f_inj m : ℝ)|) ^ (-(3 / 2 : ℝ)) else 0) =
        fun m : ℤ => (e : ℝ) * (if m = 0 then (0 : ℝ) else (1 + (A * (e : ℝ)) * |(m : ℝ)|) ^ (-(3 / 2 : ℝ))) := by
      funext m
      by_cases hm : m = 0
      · simp [f_inj, hm]
      · have hne : f_inj m ≠ 0 := mul_ne_zero (by exact_mod_cast he_pos.ne') hm
        rw [ite_eq_left ⟨hne, ⟨m, rfl⟩⟩, ite_eq_right hm]
        congr 2; dsimp only [f_inj]; push_cast; rw [abs_mul, abs_of_pos heR]; ring
    have hsumm_m : Summable (fun m : ℤ => if m = 0 then (0 : ℝ) else (1 + (A * (e : ℝ)) * |(m : ℝ)|) ^ (-(3 / 2 : ℝ))) := by
      have hs := Real.summable_abs_int_rpow (show (1 : ℝ) < 3 / 2 by norm_num)
      refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => ?_)
        (hs.mul_left ((A * (e : ℝ)) ^ (-(3 / 2 : ℝ))))
      by_cases hm : m = 0
      · rw [ite_eq_left hm]; positivity
      · rw [ite_eq_right hm]
        have hm_pos : 0 < |(m : ℝ)| := abs_pos.mpr (by exact_mod_cast hm)
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), Real.rpow_neg hm_pos.le,
          ← mul_inv, ← Real.mul_rpow (by positivity) hm_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) (3 / 2))
          (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
    have hsumm_l : Summable (fun l : ℤ => if l ≠ 0 ∧ (e : ℤ) ∣ l then (e : ℝ) * (1 + A * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) else 0) := by
      rw [← Function.Injective.summable_iff hinj (fun l hl => by
        rw [ite_eq_right]; rintro ⟨_, ⟨m, rfl⟩⟩; exact hl ⟨m, rfl⟩)]
      change Summable (fun m : ℤ => if f_inj m ≠ 0 ∧ (e : ℤ) ∣ f_inj m then
        (e : ℝ) * (1 + A * |(f_inj m : ℝ)|) ^ (-(3 / 2 : ℝ)) else 0)
      rw [hcomp]; exact hsumm_m.mul_left _
    refine ⟨hsumm_l, ?_⟩
    rw [← Function.Injective.tsum_eq hinj
      (f := fun l : ℤ => if l ≠ 0 ∧ (e : ℤ) ∣ l then (e : ℝ) * (1 + A * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) else 0)
      (fun l hl => by
        rw [Function.mem_support] at hl
        by_contra hnot
        apply hl
        rw [ite_eq_right]; rintro ⟨_, ⟨m, rfl⟩⟩; exact hnot ⟨m, rfl⟩)]
    rw [hcomp, tsum_mul_left]
    have hbd := tsum_rpow_inv_one_add_ne_zero (p := 3 / 2) (η := 0) (A := A * (e : ℝ))
      (by positivity) le_rfl (by norm_num) (by norm_num)
    simp only [Real.rpow_zero, one_mul, mul_one] at hbd
    calc (e : ℝ) * ∑' m : ℤ, (if m = 0 then (0 : ℝ) else (1 + A * (e : ℝ) * |(m : ℝ)|) ^ (-(3 / 2 : ℝ)))
        ≤ (e : ℝ) * (132 / (A * (e : ℝ))) := by gcongr
      _ = 132 / A := by field_simp [heR.ne', hA.ne']
  have hsumm_rhs : Summable (fun l : ℤ =>
      ∑ e ∈ R.divisors, if l ≠ 0 ∧ (e : ℤ) ∣ l then (e : ℝ) * (1 + A * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) else 0) :=
    summable_sum fun e he => (hper_e e he).1
  have hsumm_lhs : Summable (fun l : ℤ =>
      if l = 0 then (0 : ℝ) else (Nat.gcd R l.natAbs : ℝ) * (1 + A * |(l : ℝ)|) ^ (-(3 / 2 : ℝ))) :=
    Summable.of_nonneg_of_le (fun l => by split_ifs <;> positivity) hpt hsumm_rhs
  refine (hsumm_lhs.tsum_le_tsum hpt hsumm_rhs).trans ?_
  rw [Summable.tsum_finsetSum fun e he => (hper_e e he).1]
  refine (Finset.sum_le_card_nsmul _ _ _ fun e he => (hper_e e he).2).trans_eq ?_
  rw [nsmul_eq_mul]

theorem tsum_gcd_div_rpow_le {A : ℕ} {α : ℝ} (hA : 1 ≤ A) (hα : 0 < α) :
    (∑' R : ℕ, if R = 0 then (0 : ℝ) else (Nat.gcd R A : ℝ) / (R : ℝ) * (1 + α * (R : ℝ)) ^ (-(5 / 2 : ℝ))) ≤
      (A.divisors.card : ℝ) * (3 + Real.log (max 1 α⁻¹)) := by
  have hpt (R : ℕ) :
      (if R = 0 then (0 : ℝ) else (Nat.gcd R A : ℝ) / (R : ℝ) * (1 + α * (R : ℝ)) ^ (-(5 / 2 : ℝ))) ≤
        ∑ e ∈ A.divisors, if R ≠ 0 ∧ e ∣ R then (e : ℝ) / (R : ℝ) * (1 + α * (R : ℝ)) ^ (-(5 / 2 : ℝ)) else 0 := by
    by_cases hR : R = 0
    · simp only [hR, ↓reduceIte, ne_eq, not_true_eq_false, false_and, Finset.sum_const_zero, le_refl]
    · rw [ite_eq_right hR]
      have hg_mem : Nat.gcd R A ∈ A.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right R A, (Nat.lt_of_lt_of_le Nat.zero_lt_one hA).ne'⟩
      have hle := Finset.single_le_sum
        (f := fun e : ℕ => if R ≠ 0 ∧ e ∣ R then (e : ℝ) / (R : ℝ) * (1 + α * (R : ℝ)) ^ (-(5 / 2 : ℝ)) else 0)
        (fun e _ => by split_ifs <;> positivity) hg_mem
      rwa [ite_eq_left ⟨hR, Nat.gcd_dvd_left R A⟩] at hle
  have hper_e (e : ℕ) (he : e ∈ A.divisors) :
      Summable (fun R : ℕ => if R ≠ 0 ∧ e ∣ R then (e : ℝ) / (R : ℝ) * (1 + α * (R : ℝ)) ^ (-(5 / 2 : ℝ)) else 0) ∧
      (∑' R : ℕ, if R ≠ 0 ∧ e ∣ R then (e : ℝ) / (R : ℝ) * (1 + α * (R : ℝ)) ^ (-(5 / 2 : ℝ)) else 0) ≤
        3 + Real.log (max 1 α⁻¹) := by
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he
    have heR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
    let β : ℝ := α * (e : ℝ)
    have hβ : 0 < β := by unfold β; positivity
    let f_inj : ℕ → ℕ := fun k => e * (k + 1)
    have hinj : Function.Injective f_inj := fun a b h => by
      have := Nat.eq_of_mul_eq_mul_left he_pos h; omega
    have hcomp :
        (fun k : ℕ => if f_inj k ≠ 0 ∧ e ∣ f_inj k then
            (e : ℝ) / (f_inj k : ℝ) * (1 + α * (f_inj k : ℝ)) ^ (-(5 / 2 : ℝ)) else 0) =
        fun k : ℕ => (((k + 1 : ℕ) : ℝ))⁻¹ * (1 + β * ((k + 1 : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) := by
      funext k
      have hne : f_inj k ≠ 0 := (Nat.mul_pos he_pos (Nat.succ_pos k)).ne'
      rw [ite_eq_left ⟨hne, ⟨k + 1, rfl⟩⟩]
      dsimp only [f_inj, β]; push_cast
      rw [div_mul_eq_div_div, div_self heR.ne', one_div]
      congr 2; ring
    have hsumm_k : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ))⁻¹ * (1 + β * ((k + 1 : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ))) := by
      have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
        simpa only [Real.rpow_two] using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
        ((h1.comp_injective Nat.succ_injective).mul_left (β⁻¹))
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hle1 : (1 + β * ((k + 1 : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) ≤ (β * ((k + 1 : ℕ) : ℝ))⁻¹ := by
        rw [Real.rpow_neg (by positivity)]
        have hpow : β * ((k + 1 : ℕ) : ℝ) ≤ (1 + β * ((k + 1 : ℕ) : ℝ)) ^ (5 / 2 : ℝ) := by
          calc β * ((k + 1 : ℕ) : ℝ) ≤ 1 + β * ((k + 1 : ℕ) : ℝ) := by linarith
            _ = (1 + β * ((k + 1 : ℕ) : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (1 + β * ((k + 1 : ℕ) : ℝ)) ^ (5 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [show 0 ≤ β * ((k + 1 : ℕ) : ℝ) by positivity]) (by norm_num)
        exact inv_anti₀ (by positivity) hpow
      calc (((k + 1 : ℕ) : ℝ))⁻¹ * (1 + β * ((k + 1 : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ))
          ≤ (((k + 1 : ℕ) : ℝ))⁻¹ * (β * ((k + 1 : ℕ) : ℝ))⁻¹ := by gcongr
        _ = β⁻¹ * ((((k + 1 : ℕ) : ℝ)) ^ 2)⁻¹ := by rw [mul_inv]; ring
    have hsumm_R : Summable (fun R : ℕ => if R ≠ 0 ∧ e ∣ R then (e : ℝ) / (R : ℝ) * (1 + α * (R : ℝ)) ^ (-(5 / 2 : ℝ)) else 0) := by
      rw [← Function.Injective.summable_iff hinj (fun R hR => by
        rw [ite_eq_right]; rintro ⟨hR0, ⟨m, rfl⟩⟩
        have hm : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => hR0 (by simp [h0])
        exact hR ⟨m - 1, by dsimp [f_inj]; rw [Nat.sub_add_cancel hm]⟩)]
      change Summable (fun k : ℕ => if f_inj k ≠ 0 ∧ e ∣ f_inj k then
        (e : ℝ) / (f_inj k : ℝ) * (1 + α * (f_inj k : ℝ)) ^ (-(5 / 2 : ℝ)) else 0)
      rw [hcomp]; exact hsumm_k
    refine ⟨hsumm_R, ?_⟩
    rw [← Function.Injective.tsum_eq hinj
      (f := fun R : ℕ => if R ≠ 0 ∧ e ∣ R then (e : ℝ) / (R : ℝ) * (1 + α * (R : ℝ)) ^ (-(5 / 2 : ℝ)) else 0)
      (fun R hR => by
        rw [Function.mem_support] at hR
        by_contra hnot
        apply hR
        rw [ite_eq_right]; rintro ⟨hR0, ⟨m, rfl⟩⟩
        have hm : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => hR0 (by simp [h0])
        exact hnot ⟨m - 1, by dsimp [f_inj]; rw [Nat.sub_add_cancel hm]⟩)]
    rw [hcomp]
    refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) fun N => ?_
    set K : ℕ := ⌊β⁻¹⌋₊
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun k => k < K)]
    have hpart1 : (∑ k ∈ (Finset.range N).filter (fun k => k < K),
        (((k + 1 : ℕ) : ℝ))⁻¹ * (1 + β * ((k + 1 : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ))) ≤ 1 + Real.log (max 1 α⁻¹) := by
      have h1 (k : ℕ) : (((k + 1 : ℕ) : ℝ))⁻¹ * (1 + β * ((k + 1 : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) ≤ (((k + 1 : ℕ) : ℝ))⁻¹ := by
        have hle1 : (1 + β * ((k + 1 : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg (by positivity)]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [show 0 ≤ β * ((k + 1 : ℕ) : ℝ) by positivity]) (by norm_num))
        calc (((k + 1 : ℕ) : ℝ))⁻¹ * (1 + β * ((k + 1 : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ))
            ≤ (((k + 1 : ℕ) : ℝ))⁻¹ * 1 := by gcongr
          _ = (((k + 1 : ℕ) : ℝ))⁻¹ := mul_one _
      refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
      have hbij :
          (∑ k ∈ (Finset.range N).filter (fun k => k < K), (((k + 1 : ℕ) : ℝ))⁻¹) ≤
            ∑ m ∈ Finset.Icc 1 K, (m : ℝ)⁻¹ := by
        have heq :
            (∑ k ∈ (Finset.range N).filter (fun k => k < K), (((k + 1 : ℕ) : ℝ))⁻¹) =
              ∑ m ∈ ((Finset.range N).filter (fun k => k < K)).image (fun k : ℕ => k + 1), (m : ℝ)⁻¹ :=
          (Finset.sum_image (f := fun m : ℕ => (m : ℝ)⁻¹) (g := fun k : ℕ => k + 1)
            fun a _ b _ hab => by dsimp only at hab; omega).symm
        rw [heq]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        have hkK := (Finset.mem_filter.mp hk).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      refine (hbij.trans (harmonic_sum_le K)).trans ?_
      have hK_le : (K : ℝ) ≤ α⁻¹ := by
        have h1 : (K : ℝ) ≤ β⁻¹ := Nat.floor_le (by positivity)
        have h2 : β⁻¹ ≤ α⁻¹ := by
          unfold β; exact inv_anti₀ hα (by nlinarith [show (1 : ℝ) ≤ (e : ℝ) by exact_mod_cast he_pos])
        exact h1.trans h2
      have hmax : max (1 : ℝ) (K : ℝ) ≤ max 1 α⁻¹ := max_le_max_left 1 hK_le
      gcongr
    have hpart2 : (∑ k ∈ (Finset.range N).filter (fun k => ¬ k < K),
        (((k + 1 : ℕ) : ℝ))⁻¹ * (1 + β * ((k + 1 : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ))) ≤ 2 := by
      have h1 (k : ℕ) : (((k + 1 : ℕ) : ℝ))⁻¹ * (1 + β * ((k + 1 : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) ≤
          β⁻¹ * ((((k + 1 : ℕ) : ℝ)) ^ 2)⁻¹ := by
        have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hle1 : (1 + β * ((k + 1 : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) ≤ (β * ((k + 1 : ℕ) : ℝ))⁻¹ := by
          rw [Real.rpow_neg (by positivity)]
          have hpow : β * ((k + 1 : ℕ) : ℝ) ≤ (1 + β * ((k + 1 : ℕ) : ℝ)) ^ (5 / 2 : ℝ) := by
            calc β * ((k + 1 : ℕ) : ℝ) ≤ 1 + β * ((k + 1 : ℕ) : ℝ) := by linarith
              _ = (1 + β * ((k + 1 : ℕ) : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (1 + β * ((k + 1 : ℕ) : ℝ)) ^ (5 / 2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [show 0 ≤ β * ((k + 1 : ℕ) : ℝ) by positivity]) (by norm_num)
          exact inv_anti₀ (by positivity) hpow
        calc (((k + 1 : ℕ) : ℝ))⁻¹ * (1 + β * ((k + 1 : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ))
            ≤ (((k + 1 : ℕ) : ℝ))⁻¹ * (β * ((k + 1 : ℕ) : ℝ))⁻¹ := by gcongr
          _ = β⁻¹ * ((((k + 1 : ℕ) : ℝ)) ^ 2)⁻¹ := by rw [mul_inv]; ring
      refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
      rw [← Finset.mul_sum]
      have hbij :
          (∑ k ∈ (Finset.range N).filter (fun k => ¬ k < K), ((((k + 1 : ℕ) : ℝ)) ^ 2)⁻¹) ≤
            ∑ m ∈ Finset.Icc (K + 1) N, ((m : ℝ) ^ 2)⁻¹ := by
        have heq :
            (∑ k ∈ (Finset.range N).filter (fun k => ¬ k < K), ((((k + 1 : ℕ) : ℝ)) ^ 2)⁻¹) =
              ∑ m ∈ ((Finset.range N).filter (fun k => ¬ k < K)).image (fun k : ℕ => k + 1), ((m : ℝ) ^ 2)⁻¹ :=
          (Finset.sum_image (f := fun m : ℕ => ((m : ℝ) ^ 2)⁻¹) (g := fun k : ℕ => k + 1)
            fun a _ b _ hab => by dsimp only at hab; omega).symm
        rw [heq]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        have h1' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        have h2' := (Finset.mem_filter.mp hk).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have htail : (∑ m ∈ Finset.Icc (K + 1) N, ((m : ℝ) ^ 2)⁻¹) ≤ 2 / ((K : ℝ) + 1) := by
        by_cases hK0 : K = 0
        · rw [hK0]; simp only [Nat.cast_zero, zero_add, div_one]
          cases N with
          | zero => simp
          | succ n =>
            have heq : (∑ m ∈ Finset.Icc 1 (n + 1), ((m : ℝ) ^ 2)⁻¹) =
                1 + ∑ m ∈ Finset.Icc 2 (n + 1), ((m : ℝ) ^ 2)⁻¹ := by
              have hmem : (1 : ℕ) ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
              rw [← Finset.add_sum_erase _ _ hmem]; simp only [Nat.cast_one, one_pow, inv_one]
              rw [show (Finset.Icc 1 (n + 1)).erase 1 = Finset.Icc 2 (n + 1) by
                ext m; simp only [Finset.mem_erase, Finset.mem_Icc]; omega]
            rw [heq]
            have h2 := sum_rpow_neg_Icc_le (p := 2) (by norm_num) 1 (n + 1) le_rfl
            have heq2 : (∑ m ∈ Finset.Icc 2 (n + 1), ((m : ℝ) ^ 2)⁻¹) =
                ∑ m ∈ Finset.Icc (1 + 1) (n + 1), (m : ℝ) ^ (-(2 : ℝ)) :=
              Finset.sum_congr rfl fun m _ => by rw [Real.rpow_neg (Nat.cast_nonneg m), Real.rpow_two]
            rw [heq2]; norm_num at h2; linarith
        · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
          have h2 := sum_rpow_neg_Icc_le (p := 2) (by norm_num) K N hK1
          have heq2 : (∑ m ∈ Finset.Icc (K + 1) N, ((m : ℝ) ^ 2)⁻¹) =
              ∑ m ∈ Finset.Icc (K + 1) N, (m : ℝ) ^ (-(2 : ℝ)) :=
            Finset.sum_congr rfl fun m _ => by rw [Real.rpow_neg (Nat.cast_nonneg m), Real.rpow_two]
          rw [heq2]
          refine h2.trans ?_
          rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, show (2 - 1 : ℝ) = 1 by norm_num, div_one]
          have hK_ge : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
      have hK_gt : β⁻¹ < (K : ℝ) + 1 := Nat.lt_floor_add_one β⁻¹
      calc β⁻¹ * (∑ k ∈ (Finset.range N).filter (fun k => ¬ k < K), ((((k + 1 : ℕ) : ℝ)) ^ 2)⁻¹)
          ≤ β⁻¹ * (2 / ((K : ℝ) + 1)) := by gcongr; exact hbij.trans htail
        _ ≤ β⁻¹ * (2 / β⁻¹) := by gcongr
        _ = 2 := by field_simp [hβ.ne']
    linarith
  have hsumm_rhs : Summable (fun R : ℕ =>
      ∑ e ∈ A.divisors, if R ≠ 0 ∧ e ∣ R then (e : ℝ) / (R : ℝ) * (1 + α * (R : ℝ)) ^ (-(5 / 2 : ℝ)) else 0) :=
    summable_sum fun e he => (hper_e e he).1
  have hsumm_lhs : Summable (fun R : ℕ =>
      if R = 0 then (0 : ℝ) else (Nat.gcd R A : ℝ) / (R : ℝ) * (1 + α * (R : ℝ)) ^ (-(5 / 2 : ℝ))) :=
    Summable.of_nonneg_of_le (fun R => by split_ifs <;> positivity) hpt hsumm_rhs
  refine (hsumm_lhs.tsum_le_tsum hpt hsumm_rhs).trans ?_
  rw [Summable.tsum_finsetSum fun e he => (hper_e e he).1]
  refine (Finset.sum_le_card_nsmul _ _ _ fun e he => (hper_e e he).2).trans_eq ?_
  rw [nsmul_eq_mul]

theorem tsum_nat_rpow_decay {η α : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 4) (hα : 0 < α) :
    (∑' R : ℕ, if R = 0 then (0 : ℝ) else (R : ℝ) ^ η * (1 + α * (R : ℝ)) ^ (-(5 / 2 : ℝ))) ≤
      132 * (max 1 α⁻¹) ^ η / α := by
  have hsumm_z : Summable (fun m : ℤ => if m = 0 then (0 : ℝ) else |(m : ℝ)| ^ η * (1 + α * |(m : ℝ)|) ^ (-(5 / 2 : ℝ))) := by
    have hle (m : ℤ) : (if m = 0 then (0 : ℝ) else |(m : ℝ)| ^ η * (1 + α * |(m : ℝ)|) ^ (-(5 / 2 : ℝ))) ≤
        (max 1 α⁻¹) ^ η * (if m = 0 then (0 : ℝ) else (1 + α * |(m : ℝ)|) ^ (-(5 / 2 - η))) := by
      by_cases hm : m = 0
      · simp [hm]
      · rw [ite_eq_right hm, ite_eq_right hm]; exact rpow_mul_inv_one_add_le hα (abs_nonneg _) hη0
    have hs := Real.summable_abs_int_rpow (show (1 : ℝ) < 5 / 2 - η by linarith)
    refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) hle ?_
    refine (Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => ?_)
      (hs.mul_left (α ^ (-(5 / 2 - η))))).mul_left _
    by_cases hm : m = 0
    · rw [ite_eq_left hm]; positivity
    · rw [ite_eq_right hm]
      have hm_pos : 0 < |(m : ℝ)| := abs_pos.mpr (by exact_mod_cast hm)
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hα.le, Real.rpow_neg hm_pos.le, ← mul_inv,
        ← Real.mul_rpow hα.le hm_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) (5 / 2 - η))
        (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
  have hcast_eq (R : ℕ) :
      (if R = 0 then (0 : ℝ) else (R : ℝ) ^ η * (1 + α * (R : ℝ)) ^ (-(5 / 2 : ℝ))) =
        (if (R : ℤ) = 0 then (0 : ℝ) else |((R : ℤ) : ℝ)| ^ η * (1 + α * |((R : ℤ) : ℝ)|) ^ (-(5 / 2 : ℝ))) := by
    by_cases hR : R = 0
    · simp [hR]
    · rw [ite_eq_right hR, ite_eq_right (by exact_mod_cast hR), Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg R)]
  simp_rw [hcast_eq]
  have hle_z : (∑' R : ℕ, if (R : ℤ) = 0 then (0 : ℝ) else |((R : ℤ) : ℝ)| ^ η * (1 + α * |((R : ℤ) : ℝ)|) ^ (-(5 / 2 : ℝ))) ≤
      ∑' m : ℤ, if m = 0 then (0 : ℝ) else |(m : ℝ)| ^ η * (1 + α * |(m : ℝ)|) ^ (-(5 / 2 : ℝ)) := by
    have hinj : Function.Injective (Int.ofNat : ℕ → ℤ) := fun a b h => Int.ofNat.inj h
    exact (hsumm_z.comp_injective hinj).tsum_le_tsum_of_inj Int.ofNat hinj
      (fun _ _ => by split_ifs <;> positivity) (fun _ => le_rfl) hsumm_z
  exact hle_z.trans (tsum_rpow_inv_one_add_ne_zero hα hη0 (by linarith) (by linarith))

theorem tsum_dyadic_rpow_decay {η α : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 4) (hα : 0 < α) :
    (∑' j : ℕ, ((2 ^ j : ℕ) : ℝ) ^ (2 + η) * (1 + α * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ))) ≤
      64 * (max 1 α⁻¹) ^ η * α⁻¹ ^ 2 := by
  have hgeom_summ : Summable (fun j : ℕ => ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ j) := by
    refine summable_geometric_of_lt_one (by positivity) ?_
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hterm_tail (j : ℕ) :
      ((2 ^ j : ℕ) : ℝ) ^ (2 + η) * (1 + α * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) ≤
        α ^ (-(5 / 2 : ℝ)) * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ j := by
    have h2j : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have h1 : (1 + α * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) ≤ (α * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) (5 / 2))
        (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
    calc ((2 ^ j : ℕ) : ℝ) ^ (2 + η) * (1 + α * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ))
        ≤ ((2 ^ j : ℕ) : ℝ) ^ (2 + η) * (α * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) := by gcongr
      _ = α ^ (-(5 / 2 : ℝ)) * ((2 ^ j : ℕ) : ℝ) ^ (η - 1 / 2) := by
          rw [Real.mul_rpow hα.le h2j.le]
          calc ((2 ^ j : ℕ) : ℝ) ^ (2 + η) * (α ^ (-(5 / 2 : ℝ)) * ((2 ^ j : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)))
              = α ^ (-(5 / 2 : ℝ)) * (((2 ^ j : ℕ) : ℝ) ^ (2 + η) * ((2 ^ j : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))) := by ring
            _ = α ^ (-(5 / 2 : ℝ)) * ((2 ^ j : ℕ) : ℝ) ^ (η - 1 / 2) := by
                rw [← Real.rpow_add h2j]; congr 2; ring
      _ ≤ α ^ (-(5 / 2 : ℝ)) * ((2 ^ j : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
          gcongr
          · exact_mod_cast Nat.one_le_pow j 2 (by omega)
          · linarith
      _ = α ^ (-(5 / 2 : ℝ)) * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ j := by
          congr 1
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  have hsumm : Summable (fun j : ℕ => ((2 ^ j : ℕ) : ℝ) ^ (2 + η) * (1 + α * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ))) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hterm_tail (hgeom_summ.mul_left _)
  have h2m14 : (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ ≤ 8 := by
    have hpow : (2 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 7 / 8 := by
      have h1 : ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) = 1 / 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have h2 : (1 / 2 : ℝ) ≤ (7 / 8 : ℝ) ^ (4 : ℕ) := by norm_num
      have h3 : ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) ≤ (7 / 8 : ℝ) ^ (4 : ℕ) := h1.le.trans h2
      by_contra hgt; push Not at hgt
      have := pow_lt_pow_left₀ hgt (by norm_num) (by decide : 4 ≠ 0)
      linarith
    have hpos : (1 / 8 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by linarith
    calc (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ ≤ (1 / 8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hpos
      _ = 8 := by norm_num
  by_cases hα1 : 1 ≤ α
  · refine (hsumm.tsum_le_tsum hterm_tail (hgeom_summ.mul_left _)).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num)))]
    have hα_pow : α ^ (-(5 / 2 : ℝ)) ≤ α⁻¹ ^ 2 := by
      rw [Real.rpow_neg hα.le, inv_pow]
      refine inv_anti₀ (by positivity) ?_
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hα1 (by norm_num)
    have hmax1 : (1 : ℝ) ≤ (max 1 α⁻¹) ^ η := Real.one_le_rpow (le_max_left _ _) hη0
    have h2m_nn : 0 ≤ (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ := by
      have hlt : (2 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
      exact inv_nonneg.mpr (by linarith)
    calc α ^ (-(5 / 2 : ℝ)) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹
        ≤ α⁻¹ ^ 2 * 8 := mul_le_mul hα_pow h2m14 h2m_nn (by positivity)
      _ ≤ 64 * (max 1 α⁻¹) ^ η * α⁻¹ ^ 2 := by nlinarith [sq_nonneg α⁻¹]
  · push Not at hα1
    -- Split `j` at `J` with `2^J ≤ α⁻¹ < 2^(J + 1)`.
    set J : ℕ := Nat.log 2 ⌊α⁻¹⌋₊
    have hfl_ge1 : 1 ≤ ⌊α⁻¹⌋₊ := Nat.le_floor (by rw [Nat.cast_one, one_le_inv₀ hα]; exact hα1.le)
    have h2J_le : ((2 ^ J : ℕ) : ℝ) ≤ α⁻¹ :=
      (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))).trans (Nat.floor_le (by positivity))
    have h2J1_gt : α⁻¹ < ((2 ^ (J + 1) : ℕ) : ℝ) := by
      have h1 : ⌊α⁻¹⌋₊ < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) ⌊α⁻¹⌋₊
      have h2 : (⌊α⁻¹⌋₊ : ℝ) + 1 ≤ ((2 ^ (J + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      exact (Nat.lt_floor_add_one α⁻¹).trans_le h2
    refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) fun N => ?_
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun j => j ≤ J)]
    have hpart1 : (∑ j ∈ (Finset.range N).filter (fun j => j ≤ J),
        ((2 ^ j : ℕ) : ℝ) ^ (2 + η) * (1 + α * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ))) ≤
        2 * (max 1 α⁻¹) ^ η * α⁻¹ ^ 2 := by
      have hle_j (j : ℕ) (hj : j ≤ J) :
          ((2 ^ j : ℕ) : ℝ) ^ (2 + η) * (1 + α * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) ≤
            (max 1 α⁻¹) ^ η * ((2 ^ j : ℕ) : ℝ) ^ 2 := by
        have h1 : (1 + α * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg (by positivity)]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [show 0 ≤ α * ((2 ^ j : ℕ) : ℝ) by positivity]) (by norm_num))
        have h2j_le : ((2 ^ j : ℕ) : ℝ) ≤ max 1 α⁻¹ :=
          ((Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) hj)).trans h2J_le).trans (le_max_right _ _)
        have hpow_sp : ((2 ^ j : ℕ) : ℝ) ^ (2 + η) = ((2 ^ j : ℕ) : ℝ) ^ 2 * ((2 ^ j : ℕ) : ℝ) ^ η := by
          rw [Real.rpow_add (by positivity), Real.rpow_two]
        rw [hpow_sp]
        calc ((2 ^ j : ℕ) : ℝ) ^ 2 * ((2 ^ j : ℕ) : ℝ) ^ η * (1 + α * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ))
            ≤ ((2 ^ j : ℕ) : ℝ) ^ 2 * (max 1 α⁻¹) ^ η * 1 := by
              gcongr
          _ = (max 1 α⁻¹) ^ η * ((2 ^ j : ℕ) : ℝ) ^ 2 := by ring
      refine (Finset.sum_le_sum fun j hj => hle_j j (Finset.mem_filter.mp hj).2).trans ?_
      rw [← Finset.mul_sum]
      have hsub : (Finset.range N).filter (fun j => j ≤ J) ⊆ Finset.range (J + 1) := fun j hj =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
      have hgeom : (∑ j ∈ Finset.range (J + 1), ((2 ^ j : ℕ) : ℝ) ^ 2) ≤ 2 * ((2 ^ J : ℕ) : ℝ) ^ 2 := by
        have heq : (∑ j ∈ Finset.range (J + 1), ((2 ^ j : ℕ) : ℝ) ^ 2) = ∑ j ∈ Finset.range (J + 1), (4 : ℝ) ^ j := by
          refine Finset.sum_congr rfl fun j _ => by push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [heq, geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1)]
        have h4J : (4 : ℝ) ^ J = ((2 ^ J : ℕ) : ℝ) ^ 2 := by
          push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [pow_succ, h4J]; linarith [sq_nonneg ((2 ^ J : ℕ) : ℝ)]
      have hsum_le : (∑ j ∈ (Finset.range N).filter (fun j => j ≤ J), ((2 ^ j : ℕ) : ℝ) ^ 2) ≤
          2 * α⁻¹ ^ 2 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (hgeom.trans ?_)
        gcongr
      calc (max 1 α⁻¹) ^ η * ∑ j ∈ (Finset.range N).filter (fun j => j ≤ J), ((2 ^ j : ℕ) : ℝ) ^ 2
          ≤ (max 1 α⁻¹) ^ η * (2 * α⁻¹ ^ 2) := by gcongr
        _ = 2 * (max 1 α⁻¹) ^ η * α⁻¹ ^ 2 := by ring
    have hpart2 : (∑ j ∈ (Finset.range N).filter (fun j => ¬ j ≤ J),
        ((2 ^ j : ℕ) : ℝ) ^ (2 + η) * (1 + α * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ))) ≤
        32 * (max 1 α⁻¹) ^ η * α⁻¹ ^ 2 := by
      have hle_j (j : ℕ) (hj : J + 1 ≤ j) :
          ((2 ^ j : ℕ) : ℝ) ^ (2 + η) * (1 + α * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) ≤
            α ^ (-(5 / 2 : ℝ)) * ((2 ^ (J + 1) : ℕ) : ℝ) ^ (η - 1 / 2) * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (j - (J + 1)) := by
        have h2j : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
        have h1 : (1 + α * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) ≤ (α * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) (5 / 2))
            (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
        have h2j_eq : ((2 ^ j : ℕ) : ℝ) = ((2 ^ (J + 1) : ℕ) : ℝ) * ((2 ^ (j - (J + 1)) : ℕ) : ℝ) := by
          exact_mod_cast (by rw [← pow_add, Nat.add_sub_of_le hj] : 2 ^ j = 2 ^ (J + 1) * 2 ^ (j - (J + 1)))
        calc ((2 ^ j : ℕ) : ℝ) ^ (2 + η) * (1 + α * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ))
            ≤ ((2 ^ j : ℕ) : ℝ) ^ (2 + η) * (α * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) := by gcongr
          _ = α ^ (-(5 / 2 : ℝ)) * ((2 ^ j : ℕ) : ℝ) ^ (η - 1 / 2) := by
              rw [Real.mul_rpow hα.le h2j.le]
              calc ((2 ^ j : ℕ) : ℝ) ^ (2 + η) * (α ^ (-(5 / 2 : ℝ)) * ((2 ^ j : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)))
                  = α ^ (-(5 / 2 : ℝ)) * (((2 ^ j : ℕ) : ℝ) ^ (2 + η) * ((2 ^ j : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))) := by ring
                _ = α ^ (-(5 / 2 : ℝ)) * ((2 ^ j : ℕ) : ℝ) ^ (η - 1 / 2) := by
                    rw [← Real.rpow_add h2j]; congr 2; ring
          _ = α ^ (-(5 / 2 : ℝ)) * ((2 ^ (J + 1) : ℕ) : ℝ) ^ (η - 1 / 2) *
                ((2 ^ (j - (J + 1)) : ℕ) : ℝ) ^ (η - 1 / 2) := by
              rw [h2j_eq, Real.mul_rpow (by positivity) (by positivity)]; ring
          _ ≤ α ^ (-(5 / 2 : ℝ)) * ((2 ^ (J + 1) : ℕ) : ℝ) ^ (η - 1 / 2) *
                ((2 ^ (j - (J + 1)) : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
              gcongr
              · exact_mod_cast Nat.one_le_pow _ 2 (by omega)
              · linarith
          _ = α ^ (-(5 / 2 : ℝ)) * ((2 ^ (J + 1) : ℕ) : ℝ) ^ (η - 1 / 2) * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (j - (J + 1)) := by
              congr 1
              rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
      refine (Finset.sum_le_sum fun j hj => hle_j j (by have := (Finset.mem_filter.mp hj).2; omega)).trans ?_
      rw [← Finset.mul_sum]
      have hgeom_sum :
          (∑ j ∈ (Finset.range N).filter (fun j => ¬ j ≤ J), ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (j - (J + 1))) ≤ 8 := by
        have heq :
            (∑ j ∈ (Finset.range N).filter (fun j => ¬ j ≤ J), ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (j - (J + 1))) =
              ∑ m ∈ ((Finset.range N).filter (fun j => ¬ j ≤ J)).image (fun j : ℕ => j - (J + 1)),
                ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ m :=
          (Finset.sum_image (f := fun m : ℕ => ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ m)
            (g := fun j : ℕ => j - (J + 1)) fun a ha b hb hab => by
            dsimp only at hab
            have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; omega).symm
        rw [heq]
        refine (hgeom_summ.sum_le_tsum _ fun _ _ => by positivity).trans ?_
        rw [tsum_geometric_of_lt_one (by positivity) (by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num)))]
        exact h2m14
      have hJ_pow : ((2 ^ (J + 1) : ℕ) : ℝ) ^ (η - 1 / 2) ≤ (α⁻¹) ^ (η - 1 / 2) := by
        rw [show η - 1 / 2 = -(1 / 2 - η) by ring, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) h2J1_gt.le (by linarith))
      have hsimpl : α ^ (-(5 / 2 : ℝ)) * (α⁻¹) ^ (η - 1 / 2) = (α⁻¹) ^ η * α⁻¹ ^ 2 := by
        rw [Real.inv_rpow hα.le, Real.inv_rpow hα.le, ← Real.rpow_neg hα.le, ← Real.rpow_neg hα.le,
          ← Real.rpow_add hα, ← Real.rpow_two (α⁻¹), Real.inv_rpow hα.le, ← Real.rpow_neg hα.le,
          ← Real.rpow_add hα]
        congr 1; ring
      calc α ^ (-(5 / 2 : ℝ)) * ((2 ^ (J + 1) : ℕ) : ℝ) ^ (η - 1 / 2) *
            ∑ j ∈ (Finset.range N).filter (fun j => ¬ j ≤ J), ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (j - (J + 1))
          ≤ (α ^ (-(5 / 2 : ℝ)) * (α⁻¹) ^ (η - 1 / 2)) * 8 := by gcongr
        _ = 8 * (α⁻¹) ^ η * α⁻¹ ^ 2 := by rw [hsimpl]; ring
        _ ≤ 32 * (max 1 α⁻¹) ^ η * α⁻¹ ^ 2 := by
            have h1 : (α⁻¹) ^ η ≤ (max 1 α⁻¹) ^ η := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hη0
            nlinarith [sq_nonneg α⁻¹, Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ max 1 α⁻¹) η]
    have hnn_tot : 0 ≤ (max 1 α⁻¹) ^ η * α⁻¹ ^ 2 := by positivity
    linarith


end Bfi47Spec.Watt
end
