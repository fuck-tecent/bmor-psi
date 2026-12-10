import Mathlib
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.ZetaTools
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.BetaTools
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.AngularWindow
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.FourierMellin
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.DifferentiatedRatios

/-!
Quadratic singular series `SConst`, Euler product for `DFun`, Dirichlet series `∑ S_b b^(-z)`,
functional equation bridge `CFun(z/2) * mellin g (1 - z) = DFun(z) * mellin Hs z`,
and holomorphy + rapid vertical decay of `DFun(z) * mellin Hs z` across `z = 1`.
-/

open Complex Real Set Filter Topology MeasureTheory
open scoped BigOperators Classical

namespace GouQuadPrimes

noncomputable section

/-- Exact singular series constant `S` from the frozen statement. -/
def SConst : ℝ :=
  4 / Real.pi * ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then
    if p % 4 = 1 then (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2 else (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)
    else 1

/-- Swapped-term Dirichlet series `D(z) = ζ(z) * B(1 + z) / B(1) * A₁(-z/2, z/2) * A₃(-z/2, z/2)`. -/
def DFun (B : ℂ → ℂ) (z : ℂ) : ℂ :=
  riemannZeta z * B (1 + z) / B 1 * A1Fun (-z / 2) (z / 2) * A3Fun (-z / 2) (z / 2)

/-- Split-prime Euler product factor `∏_{p ≡ 1 (4)} (1 + p^(-z) / (p - 2))`. -/
def P1Fun (z : ℂ) : ℂ :=
  ∏' p : ℕ, if Nat.Prime p ∧ p % 4 = 1 then 1 + (p : ℂ) ^ (-z) / ((p : ℂ) - 2) else 1

/-- Inert-prime Euler product factor `∏_{p ≡ 3 (4)} (1 - p^(-1 - z))`. -/
def P3Fun (z : ℂ) : ℂ :=
  ∏' p : ℕ, if Nat.Prime p ∧ p % 4 = 3 then 1 - (p : ℂ) ^ (-1 - z) else 1

/-- Local factor of `SConst` in `ℝ`. -/
def sLocalR (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then
    if p % 4 = 1 then (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2 else (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)
  else 1

/-- Local factor of `SConst` in `ℂ`. -/
def sLocalC (p : ℕ) : ℂ := (sLocalR p : ℂ)

private lemma odd_prime_mod4_cases {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have h := hp.eq_two_or_odd
  omega

/-- Convergence and positivity of the infinite product defining `SConst`. -/
lemma SConst_hasProd_and_pos :
    HasProd sLocalC ((SConst * (Real.pi / 4) : ℝ) : ℂ) ∧ 0 < SConst := by
  let u : ℕ → ℝ := fun p => if Nat.Prime p ∧ 2 < p then 2 * (p : ℝ) ^ (-(2 : ℝ)) else 0
  have hu_sum : Summable u := by
    have hnat := (summable_nat_rpow_neg (σ := 2) (by norm_num)).mul_left 2
    refine Summable.of_nonneg_of_le (fun p => by dsimp [u]; split_ifs <;> positivity) (fun p => ?_) hnat
    dsimp [u]
    split_ifs with h1 h2
    · exfalso; exact h1.1.ne_zero h2
    · exact le_rfl
    · positivity
    · positivity
  have hu_half : ∀ p : ℕ, u p ≤ 1 / 2 := by
    intro p; dsimp [u]
    split_ifs with hp
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
      have hsq : (p : ℝ) ^ (-(2 : ℝ)) ≤ (3 : ℝ) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hp3 (by norm_num)
      have h3 : (3 : ℝ) ^ (-(2 : ℝ)) = 1 / 9 := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
      rw [h3] at hsq
      linarith
    · norm_num
  have hbd : ∀ p : ℕ, ∀ _ : ℂ, True → ‖sLocalC p - 1‖ ≤ u p := by
    intro p _ _
    dsimp only [sLocalC, sLocalR, u]
    split_ifs with hp h1
    · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (show 5 ≤ p by have h2 := hp.2; omega)
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hdiff : (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2 - 1 = -(1 / ((p : ℝ) - 1) ^ 2) := by
        field_simp [hp1_ne]; ring
      rw [hdiff, abs_neg, abs_of_pos (by positivity)]
      have hden : (p : ℝ) ^ 2 ≤ 2 * ((p : ℝ) - 1) ^ 2 := by nlinarith
      rw [Real.rpow_neg (by linarith), Real.rpow_two, div_le_iff₀ (by positivity)]
      have : (p : ℝ) ^ 2 * ((p : ℝ) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      calc
        1 = (p : ℝ) ^ 2 * ((p : ℝ) ^ 2)⁻¹ := this.symm
        _ ≤ 2 * ((p : ℝ) - 1) ^ 2 * ((p : ℝ) ^ 2)⁻¹ := by gcongr
        _ = 2 * ((p : ℝ) ^ 2)⁻¹ * ((p : ℝ) - 1) ^ 2 := by ring
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
      have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
      have hp2_ne : (p : ℝ) ^ 2 - 1 ≠ 0 := hp2_pos.ne'
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hdiff : (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) - 1 = 1 / ((p : ℝ) ^ 2 - 1) := by
        field_simp [hp2_ne]; ring
      rw [hdiff, abs_of_pos (div_pos one_pos hp2_pos)]
      have hden : (p : ℝ) ^ 2 ≤ 2 * ((p : ℝ) ^ 2 - 1) := by nlinarith
      rw [Real.rpow_neg (by linarith), Real.rpow_two, div_le_iff₀ hp2_pos]
      have : (p : ℝ) ^ 2 * ((p : ℝ) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      calc
        1 = (p : ℝ) ^ 2 * ((p : ℝ) ^ 2)⁻¹ := this.symm
        _ ≤ 2 * ((p : ℝ) ^ 2 - 1) * ((p : ℝ) ^ 2)⁻¹ := by gcongr
        _ = 2 * ((p : ℝ) ^ 2)⁻¹ * ((p : ℝ) ^ 2 - 1) := by ring
    · simp
  obtain ⟨hhasC, htprodC, _, _⟩ := tprod_differentiableOn_and_norm_le
    (f := fun p _ => sLocalC p) (U := Set.univ) isOpen_univ hu_sum hu_half
    (fun p => differentiableOn_const _) (fun p z _ => hbd p z trivial)
  have hhas_real : HasProd sLocalR (Real.exp (∑' p : ℕ, Real.log (sLocalR p))) := by
    have hs_pos : ∀ p : ℕ, 0 < sLocalR p := by
      intro p; dsimp only [sLocalR]
      split_ifs with hp h1
      · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 5 ≤ p by have := hp.2; omega)
        have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
        have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
      · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
        have : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
        positivity
      · norm_num
    have hlog_bd : ∀ p : ℕ, |Real.log (sLocalR p)| ≤ 2 * u p := by
      intro p
      have h1 : Complex.log (sLocalC p) = (Real.log (sLocalR p) : ℂ) := by
        dsimp only [sLocalC]; exact (Complex.ofReal_log (hs_pos p).le).symm
      have h2 := norm_complex_log_one_add_le ((hbd p 0 trivial).trans (hu_half p))
      have h3 : (1 : ℂ) + (sLocalC p - 1) = sLocalC p := by ring
      rw [h3, h1, Complex.norm_real, Real.norm_eq_abs] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (hbd p 0 trivial) (by norm_num))
    have hsum_r : Summable (fun p : ℕ => Real.log (sLocalR p)) :=
      Summable.of_norm_bounded (hu_sum.mul_left 2) (fun p => by simpa [Real.norm_eq_abs] using hlog_bd p)
    have hlim : Tendsto (fun s : Finset ℕ => Real.exp (∑ p ∈ s, Real.log (sLocalR p)))
        atTop (𝓝 (Real.exp (∑' p : ℕ, Real.log (sLocalR p)))) :=
      (Real.continuous_exp.tendsto _).comp hsum_r.hasSum
    refine hlim.congr fun s => ?_
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun p _ => Real.exp_log (hs_pos p)
  have htprod_eq : (∏' p : ℕ, sLocalR p) = Real.exp (∑' p : ℕ, Real.log (sLocalR p)) :=
    hhas_real.tprod_eq
  have hS_eq : SConst * (Real.pi / 4) = ∏' p : ℕ, sLocalR p := by
    dsimp only [SConst, sLocalR]
    field_simp [Real.pi_ne_zero]
  have hS_pos : 0 < SConst := by
    dsimp only [SConst]
    change 0 < 4 / Real.pi * ∏' p : ℕ, sLocalR p
    rw [htprod_eq]
    positivity
  have hhasC' : HasProd sLocalC ((SConst * (Real.pi / 4) : ℝ) : ℂ) := by
    rw [hS_eq, htprod_eq]
    have hlim : Tendsto (fun s : Finset ℕ => ((∏ p ∈ s, sLocalR p : ℝ) : ℂ))
        atTop (𝓝 ((Real.exp (∑' p : ℕ, Real.log (sLocalR p)) : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hhas_real
    refine hlim.congr fun s => ?_
    simp [sLocalC]
  exact ⟨hhasC', hS_pos⟩

/-- Holomorphy, `HasProd`, and uniform constant bound for `P1Fun` on `{z | δ < z.re}`. -/
lemma P1Fun_hasProd_and_diff {δ : ℝ} (hδ : 0 < δ) :
    (∀ z : ℂ, δ < z.re → HasProd (fun p : ℕ => if Nat.Prime p ∧ p % 4 = 1 then
        1 + (p : ℂ) ^ (-z) / ((p : ℂ) - 2) else 1) (P1Fun z)) ∧
    DifferentiableOn ℂ P1Fun {z : ℂ | δ < z.re} ∧
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, δ < z.re → ‖P1Fun z‖ ≤ C := by
  let f : ℕ → ℂ → ℂ := fun p z =>
    if Nat.Prime p ∧ p % 4 = 1 then 1 + (p : ℂ) ^ (-z) / ((p : ℂ) - 2) else 1
  let u : ℕ → ℝ := fun p =>
    if Nat.Prime p ∧ p % 4 = 1 then (5 / 3 : ℝ) * (p : ℝ) ^ (-(1 + δ)) else 0
  have hu_sum : Summable u := by
    have hnat := (summable_nat_rpow_neg (σ := 1 + δ) (by linarith)).mul_left (5 / 3 : ℝ)
    refine Summable.of_nonneg_of_le (fun p => by dsimp [u]; split_ifs <;> positivity) (fun p => ?_) hnat
    dsimp [u]
    split_ifs with h1 h2
    · exfalso; exact h1.1.ne_zero h2
    · exact le_rfl
    · positivity
    · positivity
  have hu_half : ∀ p : ℕ, u p ≤ 1 / 2 := by
    intro p; dsimp [u]
    split_ifs with hp
    · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
        have h2 := hp.1.two_le; have h1 := hp.2; exact_mod_cast (show 5 ≤ p by omega)
      have h1 : (p : ℝ) ^ (-(1 + δ)) ≤ (5 : ℝ) ^ (-(1 + δ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hp5 (by linarith)
      have h2 : (5 : ℝ) ^ (-(1 + δ)) ≤ (5 : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_neg_one] at h2
      linarith
    · norm_num
  have hU_open : IsOpen {z : ℂ | δ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf_diff : ∀ p : ℕ, DifferentiableOn ℂ (f p) {z : ℂ | δ < z.re} := by
    intro p; dsimp [f]
    split_ifs with hp
    · have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.1.ne_zero
      intro z _
      exact ((differentiableAt_const (1 : ℂ)).add
        (((differentiableAt_id.neg).const_cpow (Or.inl hp_ne)).div_const ((p : ℂ) - 2))).differentiableWithinAt
    · exact differentiableOn_const 1
  have hf_bd : ∀ p z, z ∈ {z : ℂ | δ < z.re} → ‖f p z - 1‖ ≤ u p := by
    intro p z hz
    dsimp [f, u]
    split_ifs with hp
    · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
        have h2 := hp.1.two_le; have h1 := hp.2; exact_mod_cast (show 5 ≤ p by omega)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [add_sub_cancel_left, norm_div]
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
      have hden : ‖((p : ℝ) : ℂ) - 2‖ = (p : ℝ) - 2 := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      rw [hden]
      have hden_ge : (3 / 5 : ℝ) * (p : ℝ) ≤ (p : ℝ) - 2 := by linarith
      have hpow_le : (p : ℝ) ^ (-z.re) ≤ (p : ℝ) ^ (-δ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [Set.mem_setOf_eq.mp hz])
      have hpow_split : (p : ℝ) ^ (-δ) / (p : ℝ) = (p : ℝ) ^ (-(1 + δ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one (p : ℝ), ← Real.rpow_add hp_pos]; congr 1; ring
      calc
        (p : ℝ) ^ (-z.re) / ((p : ℝ) - 2)
          ≤ (p : ℝ) ^ (-δ) / ((3 / 5 : ℝ) * (p : ℝ)) :=
            div_le_div₀ (by positivity) hpow_le (by positivity) hden_ge
        _ = (5 / 3 : ℝ) * ((p : ℝ) ^ (-δ) / (p : ℝ)) := by ring
        _ = (5 / 3 : ℝ) * (p : ℝ) ^ (-(1 + δ)) := by rw [hpow_split]
    · simp
  obtain ⟨hhas, htprod, hdiff, hnorm⟩ := tprod_differentiableOn_and_norm_le hU_open hu_sum hu_half hf_diff hf_bd
  refine ⟨fun z hz => ?_, hdiff, Real.exp (2 * ∑' p : ℕ, u p), Real.exp_pos _, hnorm⟩
  have h1 := hhas z hz
  rwa [← htprod z hz] at h1

/-- Holomorphy, `HasProd`, and uniform constant bound for `P3Fun` on `{z | δ < z.re}`. -/
lemma P3Fun_hasProd_and_diff {δ : ℝ} (hδ : 0 < δ) :
    (∀ z : ℂ, δ < z.re → HasProd (fun p : ℕ => if Nat.Prime p ∧ p % 4 = 3 then
        1 - (p : ℂ) ^ (-1 - z) else 1) (P3Fun z)) ∧
    DifferentiableOn ℂ P3Fun {z : ℂ | δ < z.re} ∧
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, δ < z.re → ‖P3Fun z‖ ≤ C := by
  let f : ℕ → ℂ → ℂ := fun p z =>
    if Nat.Prime p ∧ p % 4 = 3 then 1 - (p : ℂ) ^ (-1 - z) else 1
  let u : ℕ → ℝ := fun p =>
    if Nat.Prime p ∧ p % 4 = 3 then (p : ℝ) ^ (-(1 + δ)) else 0
  have hu_sum : Summable u := by
    have hnat := summable_nat_rpow_neg (σ := 1 + δ) (by linarith)
    refine Summable.of_nonneg_of_le (fun p => by dsimp [u]; split_ifs <;> positivity) (fun p => ?_) hnat
    dsimp [u]
    split_ifs with h1 h2
    · exfalso; exact h1.1.ne_zero h2
    · exact le_rfl
    · positivity
    · positivity
  have hu_half : ∀ p : ℕ, u p ≤ 1 / 2 := by
    intro p; dsimp [u]
    split_ifs with hp
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        have h2 := hp.2; exact_mod_cast (show 3 ≤ p by omega)
      have h1 : (p : ℝ) ^ (-(1 + δ)) ≤ (3 : ℝ) ^ (-(1 + δ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hp3 (by linarith)
      have h2 : (3 : ℝ) ^ (-(1 + δ)) ≤ (3 : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_neg_one] at h2
      linarith
    · norm_num
  have hU_open : IsOpen {z : ℂ | δ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf_diff : ∀ p : ℕ, DifferentiableOn ℂ (f p) {z : ℂ | δ < z.re} := by
    intro p; dsimp [f]
    split_ifs with hp
    · have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.1.ne_zero
      intro z _
      exact ((differentiableAt_const (1 : ℂ)).sub
        (((differentiableAt_const (-1 : ℂ)).sub differentiableAt_id).const_cpow (Or.inl hp_ne))).differentiableWithinAt
    · exact differentiableOn_const 1
  have hf_bd : ∀ p z, z ∈ {z : ℂ | δ < z.re} → ‖f p z - 1‖ ≤ u p := by
    intro p z hz
    dsimp [f, u]
    split_ifs with hp
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have h2 := hp.2; exact_mod_cast (show 3 ≤ p by omega)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [sub_sub_cancel_left, norm_neg, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
      have hre : (-1 - z).re ≤ -(1 + δ) := by
        simp [Complex.sub_re]; linarith [Set.mem_setOf_eq.mp hz]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hre
    · simp
  obtain ⟨hhas, htprod, hdiff, hnorm⟩ := tprod_differentiableOn_and_norm_le hU_open hu_sum hu_half hf_diff hf_bd
  refine ⟨fun z hz => ?_, hdiff, Real.exp (2 * ∑' p : ℕ, u p), Real.exp_pos _, hnorm⟩
  have h1 := hhas z hz
  rwa [← htprod z hz] at h1

/-! ### Euler product identity for `DFun` (`eqc:D-product`) -/

/-- Exact Euler product simplification `D(z) = SConst * ζ(z) * P1Fun(z) * P3Fun(z)` for `Re z > 0`. -/
theorem DFun_eq_eulerProduct {B : ℂ → ℂ} (hB : BetaCond B) {z : ℂ} (hz : 0 < z.re) :
    DFun B z = (SConst : ℂ) * riemannZeta z * P1Fun z * P3Fun z := by
  have hB1 : B 1 = ((Real.pi / 4 : ℝ) : ℂ) := beta_one_eq_pi_div_four hB
  have h1z_re : 1 < (1 + z).re := by simp [Complex.add_re]; linarith
  -- `HasProd` for `B (1 + z)` over `ℕ`
  have hB_hasProd : HasProd (fun p : ℕ =>
      if Nat.Prime p then (1 - cdFun p * (p : ℂ) ^ (-(1 + z)))⁻¹ else 1) (B (1 + z)) := by
    have h1 := DirichletCharacter.LSeries_eulerProduct_hasProd chi4 h1z_re
    rw [← DirichletCharacter.LFunction_eq_LSeries chi4 h1z_re, ← beta_eq_LFunction_chi4 hB] at h1
    have h2 : HasProd (Set.mulIndicator {p : ℕ | Nat.Prime p}
        (fun p : ℕ => (1 - chi4 (p : ZMod 4) * (p : ℂ) ^ (-(1 + z)))⁻¹)) (B (1 + z)) :=
      (hasProd_subtype_iff_mulIndicator (s := {p : ℕ | Nat.Prime p})).mp h1
    refine h2.congr fun s => Finset.prod_congr rfl fun p _ => ?_
    by_cases hp : Nat.Prime p
    · simp [Set.mulIndicator, hp, chi4_apply_nat]
    · simp [Set.mulIndicator, hp]
  -- `HasProd` for `A1Fun (-z / 2) (z / 2)`
  have hA1_hasProd : HasProd (fun p : ℕ =>
      if Nat.Prime p ∧ p % 4 = 1 then
        (1 - 2 * (p : ℂ) ^ (-1 - (-z / 2) - z / 2) + (p : ℂ) ^ (-1 - 2 * (z / 2))) *
        (1 - (p : ℂ) ^ (-1 - 2 * (z / 2))) / (1 - (p : ℂ) ^ (-1 - (-z / 2) - z / 2)) ^ 2
      else 1) (A1Fun (-z / 2) (z / 2)) := by
    let u : ℕ → ℝ := fun p => if Nat.Prime p ∧ p % 4 = 1 then (25 / 4 : ℝ) * (p : ℝ) ^ (-(2 : ℝ)) else 0
    have hu_sum : Summable u := by
      have hnat := (summable_nat_rpow_neg (σ := 2) (by norm_num)).mul_left (25 / 4 : ℝ)
      refine Summable.of_nonneg_of_le (fun p => by dsimp [u]; split_ifs <;> positivity) (fun p => ?_) hnat
      dsimp [u]; split_ifs with h1 h2
      · exfalso; exact h1.1.ne_zero h2
      · exact le_rfl
      · positivity
      · positivity
    have hu_half : ∀ p : ℕ, u p ≤ 1 / 2 := by
      intro p; dsimp [u]
      split_ifs with hp
      · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by have := hp.1.two_le; have := hp.2; exact_mod_cast (show 5 ≤ p by omega)
        have h1 : (p : ℝ) ^ (-(2 : ℝ)) ≤ (5 : ℝ) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hp5 (by norm_num)
        have h5 : (5 : ℝ) ^ (-(2 : ℝ)) = 1 / 25 := by rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
        rw [h5] at h1
        linarith
      · norm_num
    obtain ⟨hhas, htprod, _, _⟩ := tprod_differentiableOn_and_norm_le
      (f := fun p _ => if Nat.Prime p ∧ p % 4 = 1 then
        (1 - 2 * (p : ℂ) ^ (-1 - (-z / 2) - z / 2) + (p : ℂ) ^ (-1 - 2 * (z / 2))) *
        (1 - (p : ℂ) ^ (-1 - 2 * (z / 2))) / (1 - (p : ℂ) ^ (-1 - (-z / 2) - z / 2)) ^ 2 else 1)
      (U := Set.univ) isOpen_univ hu_sum hu_half (fun _ => differentiableOn_const _) (fun p _ _ => by
        dsimp [u]
        split_ifs with hp
        · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by have := hp.1.two_le; have := hp.2; exact_mod_cast (show 5 ≤ p by omega)
          have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
          have he1 : -1 - (-z / 2) - z / 2 = (-1 : ℂ) := by ring
          have he2 : -1 - 2 * (z / 2) = -1 - z := by ring
          rw [he1, he2]
          have h1x : 1 - (p : ℂ) ^ (-1 : ℂ) ≠ 0 := by
            intro h0
            have h1 : (p : ℂ) ^ (-1 : ℂ) = 1 := by linear_combination -h0
            rw [Complex.cpow_neg_one, inv_eq_one] at h1
            have : (p : ℝ) = 1 := by exact_mod_cast h1
            linarith
          have halg : (1 - 2 * (p : ℂ) ^ (-1 : ℂ) + (p : ℂ) ^ (-1 - z)) * (1 - (p : ℂ) ^ (-1 - z)) /
              (1 - (p : ℂ) ^ (-1 : ℂ)) ^ 2 - 1 =
              -(((p : ℂ) ^ (-1 : ℂ) - (p : ℂ) ^ (-1 - z)) / (1 - (p : ℂ) ^ (-1 : ℂ))) ^ 2 := by
            field_simp [h1x]; ring
          rw [halg, norm_neg, norm_pow, norm_div]
          have hx_n : ‖(p : ℂ) ^ (-1 : ℂ)‖ = (p : ℝ)⁻¹ := by
            rw [Complex.cpow_neg_one, norm_inv, Complex.norm_natCast]
          have hy_n : ‖(p : ℂ) ^ (-1 - z)‖ ≤ (p : ℝ)⁻¹ := by
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
            have hre : (-1 - z).re ≤ -1 := by simp [Complex.sub_re]; linarith
            calc
              (p : ℝ) ^ (-1 - z).re ≤ (p : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) hre
              _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
          have hnum : ‖(p : ℂ) ^ (-1 : ℂ) - (p : ℂ) ^ (-1 - z)‖ ≤ 2 * (p : ℝ)⁻¹ :=
            (norm_sub_le _ _).trans (by linarith)
          have hden : (4 / 5 : ℝ) ≤ ‖1 - (p : ℂ) ^ (-1 : ℂ)‖ := by
            have htri := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-1 : ℂ))
            rw [norm_one, hx_n] at htri
            have : (p : ℝ)⁻¹ ≤ 1 / 5 := by
              rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp5
            linarith
          have hq : ‖(p : ℂ) ^ (-1 : ℂ) - (p : ℂ) ^ (-1 - z)‖ / ‖1 - (p : ℂ) ^ (-1 : ℂ)‖ ≤
              (5 / 2 : ℝ) * (p : ℝ)⁻¹ := by
            calc
              ‖(p : ℂ) ^ (-1 : ℂ) - (p : ℂ) ^ (-1 - z)‖ / ‖1 - (p : ℂ) ^ (-1 : ℂ)‖
                ≤ (2 * (p : ℝ)⁻¹) / (4 / 5) := div_le_div₀ (by positivity) hnum (by norm_num) hden
              _ = (5 / 2 : ℝ) * (p : ℝ)⁻¹ := by ring
          have hsq := pow_le_pow_left₀ (by positivity) hq 2
          calc
            (‖(p : ℂ) ^ (-1 : ℂ) - (p : ℂ) ^ (-1 - z)‖ / ‖1 - (p : ℂ) ^ (-1 : ℂ)‖) ^ 2
              ≤ ((5 / 2 : ℝ) * (p : ℝ)⁻¹) ^ 2 := hsq
            _ = (25 / 4 : ℝ) * (p : ℝ) ^ (-(2 : ℝ)) := by
                rw [Real.rpow_neg hp_pos.le, Real.rpow_two]; ring
        · simp)
    have h1 := hhas 0 trivial
    have h2 := htprod 0 trivial
    rw [← h2] at h1
    exact h1
  -- `HasProd` for `A3Fun (-z / 2) (z / 2)`
  have hA3_hasProd : HasProd (fun p : ℕ =>
      if Nat.Prime p ∧ p % 4 = 3 then
        (1 - (p : ℂ) ^ (-2 - 4 * (z / 2))) / (1 - (p : ℂ) ^ (-2 - 2 * (-z / 2) - 2 * (z / 2)))
      else 1) (A3Fun (-z / 2) (z / 2)) := by
    let u : ℕ → ℝ := fun p => if Nat.Prime p ∧ p % 4 = 3 then (9 / 4 : ℝ) * (p : ℝ) ^ (-(2 : ℝ)) else 0
    have hu_sum : Summable u := by
      have hnat := (summable_nat_rpow_neg (σ := 2) (by norm_num)).mul_left (9 / 4 : ℝ)
      refine Summable.of_nonneg_of_le (fun p => by dsimp [u]; split_ifs <;> positivity) (fun p => ?_) hnat
      dsimp [u]; split_ifs with h1 h2
      · exfalso; exact h1.1.ne_zero h2
      · exact le_rfl
      · positivity
      · positivity
    have hu_half : ∀ p : ℕ, u p ≤ 1 / 2 := by
      intro p; dsimp [u]
      split_ifs with hp
      · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have := hp.2; exact_mod_cast (show 3 ≤ p by omega)
        have h1 : (p : ℝ) ^ (-(2 : ℝ)) ≤ (3 : ℝ) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hp3 (by norm_num)
        have h3 : (3 : ℝ) ^ (-(2 : ℝ)) = 1 / 9 := by rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
        rw [h3] at h1
        linarith
      · norm_num
    obtain ⟨hhas, htprod, _, _⟩ := tprod_differentiableOn_and_norm_le
      (f := fun p _ => if Nat.Prime p ∧ p % 4 = 3 then
        (1 - (p : ℂ) ^ (-2 - 4 * (z / 2))) / (1 - (p : ℂ) ^ (-2 - 2 * (-z / 2) - 2 * (z / 2))) else 1)
      (U := Set.univ) isOpen_univ hu_sum hu_half (fun _ => differentiableOn_const _) (fun p _ _ => by
        dsimp [u]
        split_ifs with hp
        · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have := hp.2; exact_mod_cast (show 3 ≤ p by omega)
          have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
          have he1 : -2 - 2 * (-z / 2) - 2 * (z / 2) = (-2 : ℂ) := by ring
          have he2 : -2 - 4 * (z / 2) = -2 - 2 * z := by ring
          rw [he1, he2]
          have h1x : 1 - (p : ℂ) ^ (-2 : ℂ) ≠ 0 := by
            intro h0
            have h1 : (p : ℂ) ^ (-2 : ℂ) = 1 := by linear_combination -h0
            have hnorm := congrArg norm h1
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, norm_one] at hnorm
            have : (p : ℝ) ^ (-(2 : ℝ)) ≤ (3 : ℝ) ^ (-(2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hp3 (by norm_num)
            have hre : (-2 : ℂ).re = -(2 : ℝ) := by simp
            have h3 : (3 : ℝ) ^ (-(2 : ℝ)) = 1 / 9 := by rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
            rw [h3] at this
            rw [hre] at hnorm
            linarith
          have halg : (1 - (p : ℂ) ^ (-2 - 2 * z)) / (1 - (p : ℂ) ^ (-2 : ℂ)) - 1 =
              ((p : ℂ) ^ (-2 : ℂ) - (p : ℂ) ^ (-2 - 2 * z)) / (1 - (p : ℂ) ^ (-2 : ℂ)) := by
            field_simp [h1x]; ring
          rw [halg, norm_div]
          have hx_n : ‖(p : ℂ) ^ (-2 : ℂ)‖ = (p : ℝ) ^ (-(2 : ℝ)) := by
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]; simp
          have hy_n : ‖(p : ℂ) ^ (-2 - 2 * z)‖ ≤ (p : ℝ) ^ (-(2 : ℝ)) := by
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
            have hre : (-2 - 2 * z).re ≤ -2 := by simp [Complex.sub_re, Complex.mul_re]; linarith
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) hre
          have hnum : ‖(p : ℂ) ^ (-2 : ℂ) - (p : ℂ) ^ (-2 - 2 * z)‖ ≤ 2 * (p : ℝ) ^ (-(2 : ℝ)) :=
            (norm_sub_le _ _).trans (by linarith)
          have hden : (8 / 9 : ℝ) ≤ ‖1 - (p : ℂ) ^ (-2 : ℂ)‖ := by
            have htri := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-2 : ℂ))
            rw [norm_one, hx_n] at htri
            have : (p : ℝ) ^ (-(2 : ℝ)) ≤ 1 / 9 := by
              have h1 := Real.rpow_le_rpow_of_nonpos (by norm_num) hp3 (by norm_num : (-(2 : ℝ)) ≤ 0)
              have h3 : (3 : ℝ) ^ (-(2 : ℝ)) = 1 / 9 := by rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
              rw [h3] at h1
              linarith
            linarith
          calc
            ‖(p : ℂ) ^ (-2 : ℂ) - (p : ℂ) ^ (-2 - 2 * z)‖ / ‖1 - (p : ℂ) ^ (-2 : ℂ)‖
              ≤ (2 * (p : ℝ) ^ (-(2 : ℝ))) / (8 / 9) := div_le_div₀ (by positivity) hnum (by norm_num) hden
            _ = (9 / 4 : ℝ) * (p : ℝ) ^ (-(2 : ℝ)) := by ring
        · simp)
    have h1 := hhas 0 trivial
    have h2 := htprod 0 trivial
    rw [← h2] at h1
    exact h1
  -- Multiply LHS `HasProd`s and RHS `HasProd`s and equate factor-by-factor
  have hLHS := (hB_hasProd.mul hA1_hasProd).mul hA3_hasProd
  have hP1 := (P1Fun_hasProd_and_diff (δ := z.re / 2) (half_pos hz)).1 z (by linarith)
  have hP3 := (P3Fun_hasProd_and_diff (δ := z.re / 2) (half_pos hz)).1 z (by linarith)
  have hRHS := (SConst_hasProd_and_pos.1.mul hP1).mul hP3
  have hfac_eq : ∀ p : ℕ,
      (if Nat.Prime p then (1 - cdFun p * (p : ℂ) ^ (-(1 + z)))⁻¹ else 1) *
        (if Nat.Prime p ∧ p % 4 = 1 then
          (1 - 2 * (p : ℂ) ^ (-1 - (-z / 2) - z / 2) + (p : ℂ) ^ (-1 - 2 * (z / 2))) *
          (1 - (p : ℂ) ^ (-1 - 2 * (z / 2))) / (1 - (p : ℂ) ^ (-1 - (-z / 2) - z / 2)) ^ 2 else 1) *
        (if Nat.Prime p ∧ p % 4 = 3 then
          (1 - (p : ℂ) ^ (-2 - 4 * (z / 2))) / (1 - (p : ℂ) ^ (-2 - 2 * (-z / 2) - 2 * (z / 2))) else 1) =
      sLocalC p *
        (if Nat.Prime p ∧ p % 4 = 1 then 1 + (p : ℂ) ^ (-z) / ((p : ℂ) - 2) else 1) *
        (if Nat.Prime p ∧ p % 4 = 3 then 1 - (p : ℂ) ^ (-1 - z) else 1) := by
    intro p
    by_cases hp : Nat.Prime p
    · by_cases hp2 : p = 2
      · subst hp2; simp [cdFun, sLocalC, sLocalR]
      · have hp_gt2 : 2 < p := by have := hp.two_le; omega
        have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
        rcases odd_prime_mod4_cases hp hp_gt2 with h1 | h3
        · have hne3 : p % 4 ≠ 3 := by omega
          have hp5 : 5 ≤ p := by omega
          have hp1_ne : (p : ℂ) - 1 ≠ 0 := by
            intro h; have := congrArg Complex.re h; simp at this; linarith [show (5 : ℝ) ≤ p by exact_mod_cast hp5]
          have hp2_ne : (p : ℂ) - 2 ≠ 0 := by
            intro h; have := congrArg Complex.re h; simp at this; linarith [show (5 : ℝ) ≤ p by exact_mod_cast hp5]
          have hcd1 : cdFun p = 1 := by simp [cdFun, h1]
          simp only [hp, hp_gt2, h1, hne3, true_and, and_self, and_false, ↓reduceIte, mul_one,
            hcd1, one_mul, sLocalC, sLocalR]
          have he1 : -1 - (-z / 2) - z / 2 = (-1 : ℂ) := by ring
          have he2 : -1 - 2 * (z / 2) = -1 - z := by ring
          have he3 : -(1 + z) = -1 - z := by ring
          rw [he1, he2, he3, Complex.cpow_neg_one]
          have hcpow_split : (p : ℂ) ^ (-1 - z) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-z) := by
            calc
              (p : ℂ) ^ (-1 - z) = (p : ℂ) ^ ((-1 : ℂ) + (-z)) := by rw [sub_eq_add_neg]
              _ = (p : ℂ) ^ (-1 : ℂ) * (p : ℂ) ^ (-z) := Complex.cpow_add _ _ hp_ne
              _ = (p : ℂ)⁻¹ * (p : ℂ) ^ (-z) := by rw [Complex.cpow_neg_one]
          have h1m_ne : 1 - (p : ℂ) ^ (-1 - z) ≠ 0 := by
            intro h0
            have hnorm := congrArg norm (show (p : ℂ) ^ (-1 - z) = 1 by linear_combination -h0)
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, norm_one] at hnorm
            have hle : (p : ℝ) ^ (-1 - z).re ≤ (5 : ℝ) ^ (-(1 : ℝ)) := by
              calc
                (p : ℝ) ^ (-1 - z).re ≤ (p : ℝ) ^ (-(1 : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ p by omega))
                    (by simp [Complex.sub_re]; linarith)
                _ ≤ (5 : ℝ) ^ (-(1 : ℝ)) :=
                  Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp5) (by norm_num)
            rw [Real.rpow_neg_one] at hle; linarith
          have h1pinv : 1 - (p : ℂ)⁻¹ ≠ 0 := by
            intro h; apply hp1_ne; field_simp [hp_ne] at h; linear_combination h
          push_cast
          rw [hcpow_split] at h1m_ne ⊢
          have hpm_ne : (p : ℂ) - (p : ℂ) ^ (-z) ≠ 0 := by
            intro h; apply h1m_ne; field_simp [hp_ne]; simpa using h
          field_simp [hp_ne, hp1_ne, hp2_ne, h1m_ne, h1pinv, hpm_ne]
        · have hne1 : p % 4 ≠ 1 := by omega
          have hp3 : 3 ≤ p := by omega
          have hp2_ne : (p : ℂ) ^ 2 - 1 ≠ 0 := by
            have hcast : ((p : ℂ) ^ 2 - 1) = ((((p : ℝ) ^ 2 - 1) : ℝ) : ℂ) := by push_cast; ring
            rw [hcast, Complex.ofReal_ne_zero]
            have hpr : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
            nlinarith
          have hcd3 : cdFun p = -1 := by simp [cdFun, hne1, h3]
          simp only [hp, hp_gt2, hne1, h3, true_and, and_self, and_false, ↓reduceIte, mul_one,
            one_mul, hcd3, sLocalC, sLocalR]
          have he1 : -2 - 2 * (-z / 2) - 2 * (z / 2) = (-2 : ℂ) := by ring
          have he2 : -2 - 4 * (z / 2) = -2 - 2 * z := by ring
          have he3 : -(1 + z) = -1 - z := by ring
          rw [he1, he2, he3]
          have hneg1 : 1 - (-1 : ℂ) * (p : ℂ) ^ (-1 - z) = 1 + (p : ℂ) ^ (-1 - z) := by ring
          rw [hneg1]
          have hsq : (p : ℂ) ^ (-2 - 2 * z) = ((p : ℂ) ^ (-1 - z)) ^ 2 := by
            rw [sq, ← Complex.cpow_add _ _ hp_ne]; congr 1; ring
          have hp_m2 : (p : ℂ) ^ (-2 : ℂ) = ((p : ℂ) ^ 2)⁻¹ := by
            rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
          have h1p_ne : 1 + (p : ℂ) ^ (-1 - z) ≠ 0 := by
            intro h0
            have hnorm := congrArg norm (show (p : ℂ) ^ (-1 - z) = -1 by linear_combination h0)
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, norm_neg, norm_one] at hnorm
            have hle : (p : ℝ) ^ (-1 - z).re ≤ (3 : ℝ) ^ (-(1 : ℝ)) := by
              calc
                (p : ℝ) ^ (-1 - z).re ≤ (p : ℝ) ^ (-(1 : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ p by omega))
                    (by simp [Complex.sub_re]; linarith)
                _ ≤ (3 : ℝ) ^ (-(1 : ℝ)) :=
                  Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp3) (by norm_num)
            rw [Real.rpow_neg_one] at hle; linarith
          have h1p2inv : 1 - ((p : ℂ) ^ 2)⁻¹ ≠ 0 := by
            intro h; apply hp2_ne; field_simp [hp_ne] at h; linear_combination h
          push_cast
          rw [hsq, hp_m2]
          field_simp [hp_ne, hp2_ne, h1p_ne, h1p2inv]
          ring
    · simp [hp, sLocalC, sLocalR]
  have hprod_eq : B (1 + z) * A1Fun (-z / 2) (z / 2) * A3Fun (-z / 2) (z / 2) =
      ((SConst * (Real.pi / 4) : ℝ) : ℂ) * P1Fun z * P3Fun z :=
    hLHS.unique (hRHS.congr fun s => Finset.prod_congr rfl fun p _ => (hfac_eq p).symm)
  dsimp only [DFun]
  have hpi4_ne : ((Real.pi / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  calc
    riemannZeta z * B (1 + z) / B 1 * A1Fun (-z / 2) (z / 2) * A3Fun (-z / 2) (z / 2)
      = riemannZeta z * (B (1 + z) * A1Fun (-z / 2) (z / 2) * A3Fun (-z / 2) (z / 2)) / B 1 := by ring
    _ = riemannZeta z * (((SConst * (Real.pi / 4) : ℝ) : ℂ) * P1Fun z * P3Fun z) / ((Real.pi / 4 : ℝ) : ℂ) := by
        rw [hprod_eq, hB1]
    _ = (SConst : ℂ) * riemannZeta z * P1Fun z * P3Fun z := by
        push_cast; field_simp [hpi4_ne]

/-! ### Dirichlet series expansion of `DFun` (`eqc:D-series`) -/

/-- Multiplicative factor `cMult(b) = S_b / SConst`. -/
def cMult (b : ℕ) : ℝ :=
  if b = 0 then 0 else
    ∏ p ∈ b.primeFactors,
      if p % 4 = 1 then ((p : ℝ) - 1) / ((p : ℝ) - 2)
      else if p % 4 = 3 then ((p : ℝ) - 1) / (p : ℝ)
      else 1

/-- Singular series coefficient `S_b` in `D(z) = ∑_{b ≥ 1} S_b b^(-z)`. -/
def SB (b : ℕ) : ℝ := SConst * cMult b

lemma SB_zero : SB 0 = 0 := by simp [SB, cMult]
lemma SB_one : SB 1 = SConst := by simp [SB, cMult]

lemma cMult_nonneg (b : ℕ) : 0 ≤ cMult b := by
  dsimp only [cMult]
  split_ifs with hb
  · exact le_rfl
  · refine Finset.prod_nonneg fun p hp => ?_
    have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    split_ifs with h1 h3
    · have : 5 ≤ p := by have := hpr.two_le; omega
      have hpr' : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
      exact div_nonneg (by linarith) (by linarith)
    · have : 3 ≤ p := by omega
      have hpr' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
      exact div_nonneg (by linarith) (by linarith)
    · norm_num

lemma cMult_le_rpow_quarter (b : ℕ) : cMult b ≤ (b : ℝ) ^ (1 / 4 : ℝ) := by
  by_cases hb0 : b = 0
  · subst hb0; simp [cMult]
  · simp only [cMult, hb0, ↓reduceIte]
    have hfac : ∀ p ∈ b.primeFactors,
        (if p % 4 = 1 then ((p : ℝ) - 1) / ((p : ℝ) - 2)
          else if p % 4 = 3 then ((p : ℝ) - 1) / (p : ℝ) else 1) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
      intro p hp
      have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_le
      have hp_rpow_ge1 : 1 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hp1 (by norm_num)
      split_ifs with h1 h3
      · have hp5_n : 5 ≤ p := by have := hpr.two_le; omega
        have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5_n
        have hle43 : ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 4 / 3 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have h43_lt : (4 / 3 : ℝ) ≤ (5 : ℝ) ^ (1 / 4 : ℝ) := by
          have h4 : (4 / 3 : ℝ) ^ (4 : ℝ) ≤ (5 : ℝ) := by norm_num
          have hpow := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [← Real.rpow_mul (by norm_num)] at hpow
          norm_num at hpow; exact hpow
        have h5p : (5 : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hp5 (by norm_num)
        linarith
      · have : ((p : ℝ) - 1) / (p : ℝ) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        linarith
      · exact hp_rpow_ge1
    have hprod_le : ∏ p ∈ b.primeFactors,
          (if p % 4 = 1 then ((p : ℝ) - 1) / ((p : ℝ) - 2)
            else if p % 4 = 3 then ((p : ℝ) - 1) / (p : ℝ) else 1) ≤
        ∏ p ∈ b.primeFactors, (p : ℝ) ^ (1 / 4 : ℝ) := by
      have hnonneg : ∀ p ∈ b.primeFactors,
          0 ≤ (if p % 4 = 1 then ((p : ℝ) - 1) / ((p : ℝ) - 2)
            else if p % 4 = 3 then ((p : ℝ) - 1) / (p : ℝ) else 1) := by
        intro p hp
        have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
        split_ifs with h1 h3
        · have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 5 ≤ p by have := hpr.two_le; omega)
          exact div_nonneg (by linarith) (by linarith)
        · have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
          exact div_nonneg (by linarith) (by linarith)
        · norm_num
      have hind : ∀ s : Finset ℕ, (∀ p ∈ s, 0 ≤ (if p % 4 = 1 then ((p : ℝ) - 1) / ((p : ℝ) - 2)
            else if p % 4 = 3 then ((p : ℝ) - 1) / (p : ℝ) else 1)) →
          (∀ p ∈ s, (if p % 4 = 1 then ((p : ℝ) - 1) / ((p : ℝ) - 2)
            else if p % 4 = 3 then ((p : ℝ) - 1) / (p : ℝ) else 1) ≤ (p : ℝ) ^ (1 / 4 : ℝ)) →
          ∏ p ∈ s, (if p % 4 = 1 then ((p : ℝ) - 1) / ((p : ℝ) - 2)
            else if p % 4 = 3 then ((p : ℝ) - 1) / (p : ℝ) else 1) ≤
            ∏ p ∈ s, (p : ℝ) ^ (1 / 4 : ℝ) := by
        intro s
        refine Finset.induction_on s (fun _ _ => by simp) fun a s ha ih h0 hle => ?_
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hle a (Finset.mem_insert_self a s))
          (ih (fun p hp => h0 p (Finset.mem_insert_of_mem hp))
              (fun p hp => hle p (Finset.mem_insert_of_mem hp)))
          (Finset.prod_nonneg fun p hp => h0 p (Finset.mem_insert_of_mem hp))
          (Real.rpow_nonneg (Nat.cast_nonneg a) _)
      exact hind b.primeFactors hnonneg hfac
    refine hprod_le.trans ?_
    have hprod_rpow : (∏ p ∈ b.primeFactors, (p : ℝ) ^ (1 / 4 : ℝ)) =
        (∏ p ∈ b.primeFactors, (p : ℝ)) ^ (1 / 4 : ℝ) := by
      refine Finset.induction_on b.primeFactors (by simp) fun a s ha ih => ?_
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
        ← Real.mul_rpow (Nat.cast_nonneg a) (Finset.prod_nonneg fun p _ => Nat.cast_nonneg p)]
    rw [hprod_rpow]
    have hprod_dvd : (∏ p ∈ b.primeFactors, p) ∣ b := Nat.prod_primeFactors_dvd b
    have hprod_le_b : (∏ p ∈ b.primeFactors, (p : ℝ)) ≤ (b : ℝ) := by
      have hnat : (∏ p ∈ b.primeFactors, p) ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hprod_dvd
      rw [← Nat.cast_prod]
      exact_mod_cast hnat
    exact Real.rpow_le_rpow (Finset.prod_nonneg fun p _ => Nat.cast_nonneg p) hprod_le_b (by norm_num)

lemma SB_nonneg (b : ℕ) : 0 ≤ SB b :=
  mul_nonneg SConst_hasProd_and_pos.2.le (cMult_nonneg b)

lemma SB_le (b : ℕ) : SB b ≤ SConst * (b : ℝ) ^ (1 / 4 : ℝ) :=
  mul_le_mul_of_nonneg_left (cMult_le_rpow_quarter b) SConst_hasProd_and_pos.2.le

/-- Absolute Dirichlet series expansion `D(z) = ∑'_{b : ℕ} S_b * b^(-z)` for `Re z > 5/4`. -/
theorem DFun_hasSum_SB {B : ℂ → ℂ} (hB : BetaCond B) {z : ℂ} (hz : 5 / 4 < z.re) :
    HasSum (fun b : ℕ => (SB b : ℂ) * (b : ℂ) ^ (-z)) (DFun B z) := by
  have hz0 : 0 < z.re := by linarith
  have hz1 : 1 < z.re := by linarith
  let f : ℕ → ℂ := fun b => if b = 0 then 0 else (cMult b : ℂ) * (b : ℂ) ^ (-z)
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 1 := by simp [f, cMult]
  have hmul : ∀ m n : ℕ, m.Coprime n → f (m * n) = f m * f n := by
    intro m n hcop
    by_cases hm0 : m = 0
    · subst hm0; simp [f]
    · by_cases hn0 : n = 0
      · subst hn0; simp [f]
      · have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
        simp only [f, hm0, hn0, hmn0, ↓reduceIte]
        have hc : cMult (m * n) = cMult m * cMult n := by
          simp only [cMult, hm0, hn0, hmn0, ↓reduceIte]
          rw [Nat.Coprime.primeFactors_mul hcop, Finset.prod_union hcop.disjoint_primeFactors]
        have hcp : ((m * n : ℕ) : ℂ) ^ (-z) = (m : ℂ) ^ (-z) * (n : ℂ) ^ (-z) := by
          rw [Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast]
          exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) (-z)
        rw [hc, Complex.ofReal_mul, hcp]; ring
  have hsum_norm : Summable (fun b : ℕ => ‖f b‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun b => ?_)
      (summable_nat_rpow_neg (σ := z.re - 1 / 4) (by linarith))
    by_cases hb0 : b = 0
    · simp [hb0, f]
    · simp only [hb0, ↓reduceIte, f, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (cMult_nonneg b)]
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hb_pos, Complex.neg_re]
      calc
        cMult b * (b : ℝ) ^ (-z.re) ≤ (b : ℝ) ^ (1 / 4 : ℝ) * (b : ℝ) ^ (-z.re) :=
          mul_le_mul_of_nonneg_right (cMult_le_rpow_quarter b) (Real.rpow_nonneg hb_pos.le _)
        _ = (b : ℝ) ^ (-(z.re - 1 / 4)) := by
            rw [← Real.rpow_add hb_pos]; congr 1; ring
  have heuler := EulerProduct.eulerProduct_hasProd_mulIndicator hf1 (fun {m n} h => hmul m n h) hsum_norm hf0
  -- Compare with `HasProd` of `riemannZeta z * P1Fun z * P3Fun z`
  have hzeta_hp : HasProd (Set.mulIndicator {p : ℕ | Nat.Prime p}
      (fun p : ℕ => (1 - (p : ℂ) ^ (-z))⁻¹)) (riemannZeta z) :=
    (hasProd_subtype_iff_mulIndicator (s := {p : ℕ | Nat.Prime p})).mp
      (riemannZeta_eulerProduct_hasProd hz1)
  have hP1_hp := (P1Fun_hasProd_and_diff (δ := z.re / 2) (half_pos hz0)).1 z (by linarith)
  have hP3_hp := (P3Fun_hasProd_and_diff (δ := z.re / 2) (half_pos hz0)).1 z (by linarith)
  have hprod_rhs := (hzeta_hp.mul hP1_hp).mul hP3_hp
  have hlocal_eq : ∀ p : ℕ,
      Set.mulIndicator {p : ℕ | Nat.Prime p} (fun q => ∑' e : ℕ, f (q ^ e)) p =
      Set.mulIndicator {p : ℕ | Nat.Prime p} (fun q => (1 - (q : ℂ) ^ (-z))⁻¹) p *
        (if Nat.Prime p ∧ p % 4 = 1 then 1 + (p : ℂ) ^ (-z) / ((p : ℂ) - 2) else 1) *
        (if Nat.Prime p ∧ p % 4 = 3 then 1 - (p : ℂ) ^ (-1 - z) else 1) := by
    intro p
    by_cases hp : Nat.Prime p
    · simp only [Set.mulIndicator_of_mem (Set.mem_setOf_eq.mpr hp), hp, true_and]
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hnorm_lt1 : ‖(p : ℂ) ^ (-z)‖ < 1 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
      have hgeom : (∑' e : ℕ, ((p : ℂ) ^ (-z)) ^ e) = (1 - (p : ℂ) ^ (-z))⁻¹ :=
        tsum_geometric_of_norm_lt_one hnorm_lt1
      have hpow_eq : ∀ e : ℕ, ((p ^ e : ℕ) : ℂ) ^ (-z) = ((p : ℂ) ^ (-z)) ^ e := by
        intro e
        induction e with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
            Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
            Complex.ofReal_natCast, Complex.ofReal_natCast, ih, pow_succ]
      let cp : ℝ := if p % 4 = 1 then ((p : ℝ) - 1) / ((p : ℝ) - 2)
        else if p % 4 = 3 then ((p : ℝ) - 1) / (p : ℝ) else 1
      have hc_pow : ∀ e : ℕ, 1 ≤ e → cMult (p ^ e) = cp := by
        intro e he
        have hpe0 : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
        simp only [cMult, hpe0, ↓reduceIte, Nat.primeFactors_pow p (by omega : e ≠ 0),
          hp.primeFactors, Finset.prod_singleton]
        rfl
      have htsum_split : (∑' e : ℕ, f (p ^ e)) = 1 + (cp : ℂ) * ((1 - (p : ℂ) ^ (-z))⁻¹ - 1) := by
        have hsumm_g : Summable (fun e : ℕ => ((p : ℂ) ^ (-z)) ^ e) :=
          summable_geometric_of_norm_lt_one hnorm_lt1
        have hsumm_f : Summable (fun e : ℕ => f (p ^ e)) := by
          have hsub : Summable (fun e : ℕ => ‖f (p ^ e)‖) :=
            hsum_norm.comp_injective (Nat.pow_right_injective hp.two_le)
          exact hsub.of_norm
        rw [hsumm_f.tsum_eq_zero_add, pow_zero, hf1]
        congr 1
        have htail_eq : (fun e : ℕ => f (p ^ (e + 1))) = fun e : ℕ => (cp : ℂ) * (((p : ℂ) ^ (-z)) ^ (e + 1)) := by
          ext e
          have hne0 : p ^ (e + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
          simp only [f, hne0, ↓reduceIte, hc_pow (e + 1) (by omega), hpow_eq]
        rw [htail_eq, tsum_mul_left]
        congr 1
        have h0 := hsumm_g.tsum_eq_zero_add
        rw [pow_zero, hgeom] at h0
        linear_combination -h0
      rw [htsum_split]
      have h1m_ne : 1 - (p : ℂ) ^ (-z) ≠ 0 := by
        intro h0
        have : (p : ℂ) ^ (-z) = 1 := by linear_combination -h0
        rw [this, norm_one] at hnorm_lt1; linarith
      by_cases hp2 : p = 2
      · subst hp2; simp [cp]
      · have hp_gt2 : 2 < p := by have := hp.two_le; omega
        rcases odd_prime_mod4_cases hp hp_gt2 with h1 | h3
        · have hne3 : p % 4 ≠ 3 := by omega
          have hp5 : 5 ≤ p := by omega
          have hp2_ne : (p : ℂ) - 2 ≠ 0 := by
            intro h; have := congrArg Complex.re h; simp at this
            linarith [show (5 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp5]
          simp only [cp, h1, hne3, ↓reduceIte, mul_one]
          push_cast
          field_simp [h1m_ne, hp2_ne]; ring
        · have hne1 : p % 4 ≠ 1 := by omega
          simp only [cp, h3, hne1, ↓reduceIte, mul_one]
          have hcpow_split : (p : ℂ) ^ (-1 - z) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-z) := by
            calc
              (p : ℂ) ^ (-1 - z) = (p : ℂ) ^ ((-1 : ℂ) + (-z)) := by rw [sub_eq_add_neg]
              _ = (p : ℂ) ^ (-1 : ℂ) * (p : ℂ) ^ (-z) := Complex.cpow_add _ _ hp_ne
              _ = (p : ℂ)⁻¹ * (p : ℂ) ^ (-z) := by rw [Complex.cpow_neg_one]
          push_cast
          rw [hcpow_split]
          field_simp [h1m_ne, hp_ne]; ring
    · simp [hp]
  have htsum_eq : (∑' b : ℕ, f b) = riemannZeta z * P1Fun z * P3Fun z :=
    heuler.unique (hprod_rhs.congr fun s => Finset.prod_congr rfl fun p _ => (hlocal_eq p).symm)
  have hhas_f : HasSum f (riemannZeta z * P1Fun z * P3Fun z) := by
    rw [← htsum_eq]; exact hsum_norm.of_norm.hasSum
  have hhas_S := hhas_f.mul_left (SConst : ℂ)
  rw [← mul_assoc, ← mul_assoc, ← DFun_eq_eulerProduct hB hz0] at hhas_S
  refine hhas_S.congr_fun fun b => ?_
  by_cases hb0 : b = 0
  · subst hb0; simp [f, SB, cMult]
  · simp [f, SB, hb0, mul_assoc]

/-! ### Functional equation bridge (`eqc:FE`) -/

/-- Exact functional equation identity `CFun B (z / 2) * mellin g (1 - z) = DFun B z * mellin Hs z`. -/
theorem CFun_mul_mellin_g_eq_DFun_mul_mellin_Hs {B : ℂ → ℂ} {J : ℕ} {δ : ℝ}
    (w : AngularWindowData J δ) {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1) :
    CFun B (z / 2) * mellin (fun t : ℝ => w.g t) (1 - z) =
      DFun B z * mellin (fun u : ℝ => w.Hs u) z := by
  have hfm := angular_fourier_mellin w hz0 hz1
  have hz_ne_neg_nat : ∀ n : ℕ, z ≠ -n := by
    intro n h; have := congrArg Complex.re h; simp at this; linarith
  have hz_ne_one : z ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hfe := riemannZeta_one_sub hz_ne_neg_nat hz_ne_one
  dsimp only [CFun, DFun]
  have h12 : 1 - 2 * (z / 2) = 1 - z := by ring
  have h1p : 1 + 2 * (z / 2) = 1 + z := by ring
  have hneg : -(z / 2) = -z / 2 := by ring
  rw [h12, h1p, hneg, hfe, hfm]
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; ring
  rw [h2pi]
  ring

/-! ### Holomorphy and rapid vertical decay of `DFun(z) * mellin Hs z` on `Re z > 0` -/

/-- Holomorphic extension of `DFun B z * mellin (fun u => w.Hs u) z` across the removable singularity `z = 1`. -/
def DHsFun (B : ℂ → ℂ) {J : ℕ} {δ : ℝ} (w : AngularWindowData J δ) (z : ℂ) : ℂ :=
  if z = 1 then
    (SConst : ℂ) * deriv (fun s : ℂ => mellin (fun u : ℝ => w.Hs u) s) 1 * P1Fun 1 * P3Fun 1
  else
    DFun B z * mellin (fun u : ℝ => w.Hs u) z

lemma DHsFun_eq_of_ne_one (B : ℂ → ℂ) {J : ℕ} {δ : ℝ} (w : AngularWindowData J δ)
    {z : ℂ} (hz : z ≠ 1) :
    DHsFun B w z = DFun B z * mellin (fun u : ℝ => w.Hs u) z := by
  simp [DHsFun, hz]

/-- `DHsFun B w` is holomorphic on `{z | 0 < z.re}` and decays rapidly along every vertical strip. -/
theorem DHsFun_holomorphic_and_decay {B : ℂ → ℂ} (hB : BetaCond B) {J : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (w : AngularWindowData J δ) :
    DifferentiableOn ℂ (DHsFun B w) {z : ℂ | 0 < z.re} ∧
    ∀ {σ₁ σ₂ : ℝ}, 0 < σ₁ → σ₁ ≤ σ₂ → ∀ N : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, σ₁ ≤ z.re → z.re ≤ σ₂ →
        ‖DHsFun B w z‖ ≤ C / (1 + |z.im|) ^ N := by
  have hHs_diff : Differentiable ℂ (fun s : ℂ => mellin (fun u : ℝ => w.Hs u) s) :=
    mellin_Hs_differentiable hδ0 hδ1 w
  have hHs_one : mellin (fun u : ℝ => w.Hs u) 1 = 0 := mellin_Hs_one_eq_zero w
  have hDHs_diff : DifferentiableOn ℂ (DHsFun B w) {z : ℂ | 0 < z.re} := by
    have hU_open : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h1_mem : (1 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
    have hU_nhds : {z : ℂ | 0 < z.re} ∈ 𝓝 (1 : ℂ) := hU_open.mem_nhds h1_mem
    rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff hU_nhds]
    have hP1_half := P1Fun_hasProd_and_diff (δ := 1 / 2) (by norm_num)
    have hP3_half := P3Fun_hasProd_and_diff (δ := 1 / 2) (by norm_num)
    constructor
    · intro z hz
      have hz0 : 0 < z.re := hz.1
      have hz1 : z ≠ 1 := hz.2
      have hP1_z := P1Fun_hasProd_and_diff (δ := z.re / 2) (half_pos hz0)
      have hP3_z := P3Fun_hasProd_and_diff (δ := z.re / 2) (half_pos hz0)
      have hopen_z : IsOpen {w : ℂ | z.re / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      have hz_mem : z ∈ {w : ℂ | z.re / 2 < w.re} := by simp; linarith
      have hd_P1 : DifferentiableAt ℂ P1Fun z :=
        (hP1_z.2.1 z hz_mem).differentiableAt (hopen_z.mem_nhds hz_mem)
      have hd_P3 : DifferentiableAt ℂ P3Fun z :=
        (hP3_z.2.1 z hz_mem).differentiableAt (hopen_z.mem_nhds hz_mem)
      have hd_prod : DifferentiableAt ℂ
          (fun s : ℂ => (SConst : ℂ) * riemannZeta s * P1Fun s * P3Fun s * mellin (fun u : ℝ => w.Hs u) s) z :=
        ((((differentiableAt_const _).mul (differentiableAt_riemannZeta hz1)).mul hd_P1).mul hd_P3).mul
          (hHs_diff z)
      have hloc : DHsFun B w =ᶠ[𝓝 z]
          fun s : ℂ => (SConst : ℂ) * riemannZeta s * P1Fun s * P3Fun s * mellin (fun u : ℝ => w.Hs u) s := by
        filter_upwards [(hU_open.inter isOpen_ne).mem_nhds ⟨hz0, hz1⟩] with s hs
        rw [DHsFun_eq_of_ne_one B w hs.2, DFun_eq_eulerProduct hB hs.1]
      exact (hd_prod.congr_of_eventuallyEq hloc).differentiableWithinAt
    · -- Continuity at `z = 1` via removable singularity limit
      have hslope : Tendsto (fun s : ℂ => (mellin (fun u : ℝ => w.Hs u) s) / (s - 1))
          (𝓝[≠] (1 : ℂ)) (𝓝 (deriv (fun s : ℂ => mellin (fun u : ℝ => w.Hs u) s) 1)) := by
        have h1 := hasDerivAt_iff_tendsto_slope.mp (hHs_diff 1).hasDerivAt
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s _
        simp [slope, vsub_eq_sub, smul_eq_mul, hHs_one, div_eq_inv_mul]
      have hres : Tendsto (fun s : ℂ => (s - 1) * riemannZeta s) (𝓝[≠] (1 : ℂ)) (𝓝 1) :=
        riemannZeta_residue_one
      have hopen_half : IsOpen {s : ℂ | (1 / 2 : ℝ) < s.re} := isOpen_lt continuous_const Complex.continuous_re
      have h1_half : (1 : ℂ) ∈ {s : ℂ | (1 / 2 : ℝ) < s.re} := by simp; norm_num
      have hP1_cont : Tendsto P1Fun (𝓝[≠] (1 : ℂ)) (𝓝 (P1Fun 1)) :=
        (((hP1_half.2.1 1 h1_half).differentiableAt (hopen_half.mem_nhds h1_half)).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds
      have hP3_cont : Tendsto P3Fun (𝓝[≠] (1 : ℂ)) (𝓝 (P3Fun 1)) :=
        (((hP3_half.2.1 1 h1_half).differentiableAt (hopen_half.mem_nhds h1_half)).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds
      have hlim_prod : Tendsto (fun s : ℂ =>
            (SConst : ℂ) * (((s - 1) * riemannZeta s) * (mellin (fun u : ℝ => w.Hs u) s / (s - 1))) *
              P1Fun s * P3Fun s)
          (𝓝[≠] (1 : ℂ))
          (𝓝 ((SConst : ℂ) * (1 * deriv (fun s : ℂ => mellin (fun u : ℝ => w.Hs u) s) 1) *
            P1Fun 1 * P3Fun 1)) :=
        (((tendsto_const_nhds.mul (hres.mul hslope)).mul hP1_cont).mul hP3_cont)
      simp only [one_mul] at hlim_prod
      have hval1 : DHsFun B w 1 =
          (SConst : ℂ) * deriv (fun s : ℂ => mellin (fun u : ℝ => w.Hs u) s) 1 * P1Fun 1 * P3Fun 1 := by
        simp [DHsFun]
      have hlim_DHs : Tendsto (DHsFun B w) (𝓝[≠] (1 : ℂ)) (𝓝 (DHsFun B w 1)) := by
        rw [hval1]
        refine hlim_prod.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds h1_mem), self_mem_nhdsWithin] with s hs0 hs1
        have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
        rw [DHsFun_eq_of_ne_one B w hs1, DFun_eq_eulerProduct hB hs0]
        field_simp [hs1']
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ', hδ', hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim_DHs ε hε
      refine ⟨δ', hδ', fun s hs => ?_⟩
      by_cases h1 : s = 1
      · subst h1; simpa using hε
      · exact hball h1 hs
  refine ⟨hDHs_diff, fun {σ₁ σ₂} hσ₁ hσ₁₂ N => ?_⟩
  -- Rapid vertical decay on `σ₁ ≤ z.re ≤ σ₂`
  obtain ⟨C₁, hC₁, hP1_bd⟩ := (P1Fun_hasProd_and_diff (δ := σ₁ / 2) (half_pos hσ₁)).2.2
  obtain ⟨C₃, hC₃, hP3_bd⟩ := (P3Fun_hasProd_and_diff (δ := σ₁ / 2) (half_pos hσ₁)).2.2
  obtain ⟨C_m, hC_m, hmell_bd⟩ := mellin_Hs_rapid_decay hδ0 hδ1 w σ₁ σ₂ (N + 2)
  -- Compact box `σ₁ ≤ z.re ≤ σ₂, |z.im| ≤ 1` is compact and `DHsFun B w` is continuous there
  let Kbox : Set ℂ := {z : ℂ | σ₁ ≤ z.re ∧ z.re ≤ σ₂ ∧ |z.im| ≤ 1}
  have hKbox_sub : Kbox ⊆ {z : ℂ | 0 < z.re} := fun z hz => lt_of_lt_of_le hσ₁ hz.1
  have hKbox_cpt : IsCompact Kbox := by
    have heq : Kbox = (Complex.equivRealProdCLM.toHomeomorph) ⁻¹' (Set.Icc σ₁ σ₂ ×ˢ Set.Icc (-1 : ℝ) 1) := by
      ext z; simp [Kbox, abs_le]; tauto
    rw [heq]
    exact (Complex.equivRealProdCLM.toHomeomorph).isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  have hcont_K : ContinuousOn (fun z : ℂ => ‖DHsFun B w z‖) Kbox :=
    (hDHs_diff.continuousOn.mono hKbox_sub).norm
  obtain ⟨Bbox, hBbox⟩ : ∃ Bbox : ℝ, 0 ≤ Bbox ∧ ∀ z ∈ Kbox, ‖DHsFun B w z‖ ≤ Bbox := by
    by_cases hne : Kbox.Nonempty
    · obtain ⟨z₀, _, hmax⟩ := hKbox_cpt.exists_isMaxOn hne hcont_K
      exact ⟨max ‖DHsFun B w z₀‖ 0, le_max_right _ _, fun z hz => (hmax hz).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun z hz => absurd ⟨z, hz⟩ hne⟩
  let δz : ℝ := min σ₁ 1
  have hδz : 0 < δz := lt_min hσ₁ zero_lt_one
  let C_hi : ℝ := SConst * (2 / δz) * C₁ * C₃ * C_m * (1 + σ₂)
  let C : ℝ := max (Bbox * 2 ^ N + 1) C_hi
  have hC_pos : 0 < C := lt_of_lt_of_le (by have := hBbox.1; positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun z hz1 hz2 => ?_⟩
  by_cases him : |z.im| ≤ 1
  · have hz_mem : z ∈ Kbox := ⟨hz1, hz2, him⟩
    have h1 : ‖DHsFun B w z‖ ≤ Bbox := hBbox.2 z hz_mem
    have h2 : (1 + |z.im|) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
    rw [le_div_iff₀ (by positivity)]
    calc
      ‖DHsFun B w z‖ * (1 + |z.im|) ^ N ≤ Bbox * 2 ^ N :=
        mul_le_mul h1 h2 (by positivity) hBbox.1
      _ ≤ Bbox * 2 ^ N + 1 := by linarith
      _ ≤ C := le_max_left _ _
  · push Not at him
    have hz_ne1 : z ≠ 1 := by
      intro h; rw [h] at him; simp at him; linarith
    have hz_pos : 0 < z.re := lt_of_lt_of_le hσ₁ hz1
    have hz_re_ge : δz ≤ z.re := le_trans (min_le_left _ _) hz1
    have hz_dist1 : δz ≤ ‖z - 1‖ := by
      have h1 : |z.im| ≤ ‖z - 1‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - 1)
      exact (min_le_right _ _).trans (le_trans him.le h1)
    have hzeta := norm_riemannZeta_le_of_re_pos hδz hz_re_ge hz_dist1
    have hP1 := hP1_bd z (by linarith)
    have hP3 := hP3_bd z (by linarith)
    have hmell := hmell_bd z hz1 hz2
    rw [DHsFun_eq_of_ne_one B w hz_ne1, DFun_eq_eulerProduct hB hz_pos,
      norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg SConst_hasProd_and_pos.2.le]
    have hnorm_le : ‖z‖ ≤ (1 + σ₂) * (1 + |z.im|) := by
      have h1 := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_pos hz_pos] at h1
      nlinarith [abs_nonneg z.im]
    have hS_nn : 0 ≤ SConst := SConst_hasProd_and_pos.2.le
    calc
      SConst * ‖riemannZeta z‖ * ‖P1Fun z‖ * ‖P3Fun z‖ * ‖mellin (fun u : ℝ => w.Hs u) z‖
        ≤ SConst * ((2 / δz) * ‖z‖) * C₁ * C₃ * (C_m / (1 + |z.im|) ^ (N + 2)) := by gcongr
      _ ≤ SConst * ((2 / δz) * ((1 + σ₂) * (1 + |z.im|))) * C₁ * C₃ *
            (C_m / (1 + |z.im|) ^ (N + 2)) := by gcongr
      _ = C_hi * ((1 + |z.im|) / (1 + |z.im|) ^ (N + 2)) := by dsimp only [C_hi]; ring
      _ ≤ C_hi / (1 + |z.im|) ^ N := by
            have h1t : 1 ≤ 1 + |z.im| := by linarith [abs_nonneg z.im]
            have h1t_pos : 0 < 1 + |z.im| := by linarith
            have hσ₂_pos : 0 < σ₂ := lt_of_lt_of_le hσ₁ hσ₁₂
            have hChi_nn : 0 ≤ C_hi := by dsimp [C_hi]; positivity
            have hdiv : (1 + |z.im|) / (1 + |z.im|) ^ (N + 2) ≤ 1 / (1 + |z.im|) ^ N := by
              rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
              have : (1 + |z.im|) ^ (N + 2) = (1 + |z.im|) ^ N * (1 + |z.im|) ^ 2 := by ring
              have hsq : 1 + |z.im| ≤ (1 + |z.im|) ^ 2 := by nlinarith
              rw [this, mul_comm (1 + |z.im|)]
              exact mul_le_mul_of_nonneg_left hsq (by positivity)
            calc
              C_hi * ((1 + |z.im|) / (1 + |z.im|) ^ (N + 2))
                ≤ C_hi * (1 / (1 + |z.im|) ^ N) := mul_le_mul_of_nonneg_left hdiv hChi_nn
              _ = C_hi / (1 + |z.im|) ^ N := by ring
      _ ≤ C / (1 + |z.im|) ^ N :=
            div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

end

end GouQuadPrimes
