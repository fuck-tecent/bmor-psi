import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionAnalytic
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionPropagate
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.TypeITypeIIWeylAux

/-!
# AP Linear Exponential Sum and Unified B-Parameterized Pipeline
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real

noncomputable section

lemma linear_exp_sum_on_ap {w H b : ℕ} (hw : 2 ≤ w) (hH : 16 ≤ H)
    (hb : b < primorial w) (hbcop : Nat.Coprime b (primorial w))
    {c_e C_e : ℝ} (hc_e : 0 < c_e) (hC_e : 0 < C_e)
    (hExpN : ∀ α : ℝ,
      ‖(((primorial w * H + b : ℕ) : ℝ) : ℂ)⁻¹ *
        ∑ n ∈ Icc 1 (primorial w * H + b),
          (((ArithmeticFunction.vonMangoldt n -
            lambdaQ (roughQ (primorial w * H + b)) n : ℝ) : ℂ) *
            eR (α * (n : ℝ)))‖ ≤
        C_e * Real.exp (-c_e * (Real.log ((primorial w * H + b : ℕ) : ℝ)) ^ (1 / 10 : ℝ))) :
    ∀ α : ℝ,
      ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
        (((ArithmeticFunction.vonMangoldt (primorial w * h + b) -
          lambdaQ (roughQ (primorial w * H + b)) (primorial w * h + b) : ℝ) : ℂ) *
          eR (α * (h : ℝ)))‖ ≤
        2 * (primorial w : ℝ) * C_e * Real.exp (-c_e * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ)) +
          (Real.log (primorial w : ℝ) + Real.exp 8 * (Real.log ((primorial w * H + b : ℕ) : ℝ)) ^ 3) / (H : ℝ) := by
  intro α
  set W := primorial w; set N := W * H + b
  have hWpos : 0 < W := primorial_pos w
  have : NeZero W := ⟨hWpos.ne'⟩
  have hW2 : 2 ≤ W := Nat.le_of_dvd hWpos (Finset.dvd_prod_of_mem _
    (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hw⟩, Nat.prime_two⟩))
  have hb1 : 1 ≤ b := by
    by_contra h0; push Not at h0
    have hb0 : b = 0 := by omega
    rw [hb0, Nat.coprime_zero_left] at hbcop; omega
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hWposR : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hWpos
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by dsimp [N]; nlinarith)
  let g : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - lambdaQ (roughQ N) n
  have hsplit_ap :
      ∑ n ∈ Icc 1 N, (if n % W = b then (g n : ℂ) * eR ((α / (W : ℝ)) * (n : ℝ)) else 0) =
      (g b : ℂ) * eR ((α / (W : ℝ)) * (b : ℝ)) +
        eR ((α / (W : ℝ)) * (b : ℝ)) * ∑ h ∈ Icc 1 H, (g (W * h + b) : ℂ) * eR (α * (h : ℝ)) := by
    rw [← Finset.sum_filter]
    have hset : (Icc 1 N).filter (fun n => n % W = b) = insert b ((Icc 1 H).image (fun h => W * h + b)) := by
      ext n; simp only [mem_filter, mem_Icc, mem_insert, mem_image]
      constructor
      · rintro ⟨⟨_, hnN⟩, hmod⟩
        have hdm := Nat.div_add_mod n W; rw [hmod] at hdm
        have hnle : W * (n / W) + b ≤ W * H + b := hdm.symm ▸ hnN
        by_cases h0 : n / W = 0
        · left; rw [h0, mul_zero, zero_add] at hdm; exact hdm.symm
        · right; refine ⟨n / W, ⟨Nat.pos_of_ne_zero h0, Nat.le_of_mul_le_mul_left (by omega : W * (n / W) ≤ W * H) hWpos⟩, hdm⟩
      · rintro (rfl | ⟨h, ⟨hh1, hhH⟩, rfl⟩)
        · exact ⟨⟨hb1, by dsimp [N]; nlinarith⟩, Nat.mod_eq_of_lt hb⟩
        · exact ⟨⟨by nlinarith, by dsimp [N]; nlinarith⟩, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]⟩
    have hnot : b ∉ (Icc 1 H).image (fun h => W * h + b) := by
      simp only [mem_image, mem_Icc]; rintro ⟨h, ⟨hh1, _⟩, hEq⟩; nlinarith
    have hinj : Set.InjOn (fun h => W * h + b) (Icc 1 H : Set ℕ) := fun _ _ _ _ hEq =>
      Nat.eq_of_mul_eq_mul_left hWpos (by dsimp only at hEq; omega)
    rw [hset, Finset.sum_insert hnot, Finset.sum_image hinj, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun h _ => ?_
    rw [show (α / (W : ℝ)) * ((W * h + b : ℕ) : ℝ) = (α / (W : ℝ)) * (b : ℝ) + α * (h : ℝ) by
      push_cast; field_simp [hWposR.ne']; ring, eR_add]; ring
  have horth :
      ∑ n ∈ Icc 1 N, (if n % W = b then (g n : ℂ) * eR ((α / (W : ℝ)) * (n : ℝ)) else 0) =
      (W : ℂ)⁻¹ * ∑ x : ZMod W, eP W (-(x * (b : ZMod W))) *
        ∑ n ∈ Icc 1 N, (g n : ℂ) * eR (((α + (x.val : ℝ)) / (W : ℝ)) * (n : ℝ)) := by
    have hpt : ∀ n : ℕ, (if n % W = b then (1 : ℂ) else 0) =
        (W : ℂ)⁻¹ * ∑ x : ZMod W, eP W (-(x * (b : ZMod W))) * eR (((x.val : ℝ) / (W : ℝ)) * (n : ℝ)) := fun n => by
      have hmod : n % W = b ↔ (n : ZMod W) - (b : ZMod W) = 0 := by
        rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hb]
      have h1 := sum_eP_mul W ((n : ZMod W) - (b : ZMod W))
      have h2 : ∑ x : ZMod W, eP W (((n : ZMod W) - (b : ZMod W)) * x) =
          ∑ x : ZMod W, eP W (-(x * (b : ZMod W))) * eR (((x.val : ℝ) / (W : ℝ)) * (n : ℝ)) :=
        Finset.sum_congr rfl fun x _ => by
          rw [show ((n : ZMod W) - (b : ZMod W)) * x = -(x * (b : ZMod W)) + x * (n : ZMod W) by ring,
            eP_add, eP_nat_mul_eq_eR]
      rw [h2] at h1; rw [h1]
      by_cases hc : n % W = b
      · rw [ite_eq_left hc, ite_eq_left (hmod.mp hc), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hWpos.ne')]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hmod.mpr h)), mul_zero]
    have hstep : ∀ n ∈ Icc 1 N,
        (if n % W = b then (g n : ℂ) * eR ((α / (W : ℝ)) * (n : ℝ)) else 0) =
        (W : ℂ)⁻¹ * ∑ x : ZMod W, eP W (-(x * (b : ZMod W))) *
          ((g n : ℂ) * eR (((α + (x.val : ℝ)) / (W : ℝ)) * (n : ℝ))) := fun n _ => by
      rw [show (if n % W = b then (g n : ℂ) * eR ((α / (W : ℝ)) * (n : ℝ)) else 0) =
          (if n % W = b then (1 : ℂ) else 0) * ((g n : ℂ) * eR ((α / (W : ℝ)) * (n : ℝ))) by split_ifs <;> simp,
        hpt n, mul_assoc, Finset.sum_mul]
      refine congrArg ((W : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun x _ => ?_)
      rw [show ((α + (x.val : ℝ)) / (W : ℝ)) * (n : ℝ) =
        ((x.val : ℝ) / (W : ℝ)) * (n : ℝ) + (α / (W : ℝ)) * (n : ℝ) by ring, eR_add]; ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, Finset.sum_comm]
    exact congrArg ((W : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm)
  have hnorm_lhs :
      ‖∑ n ∈ Icc 1 N, (if n % W = b then (g n : ℂ) * eR ((α / (W : ℝ)) * (n : ℝ)) else 0)‖ ≤
      (N : ℝ) * (C_e * Real.exp (-c_e * (Real.log (N : ℝ)) ^ (1 / 10 : ℝ))) := by
    rw [horth, norm_mul, norm_inv, Complex.norm_natCast]
    calc (W : ℝ)⁻¹ * ‖∑ x : ZMod W, _‖
        ≤ (W : ℝ)⁻¹ * ∑ _x : ZMod W, ((N : ℝ) * (C_e * Real.exp (-c_e * (Real.log (N : ℝ)) ^ (1 / 10 : ℝ)))) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => by
            rw [norm_mul, norm_eP, one_mul]
            have hE := hExpN ((α + (x.val : ℝ)) / (W : ℝ))
            rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNposR] at hE
            have hm := mul_le_mul_of_nonneg_left hE hNposR.le
            rwa [← mul_assoc, mul_inv_cancel₀ hNposR.ne', one_mul] at hm)) (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hWposR.ne', one_mul]
  have hgb : |g b| ≤ Real.log (W : ℝ) + Real.exp 8 * (Real.log (N : ℝ)) ^ 3 := by
    have hL : |ArithmeticFunction.vonMangoldt b| ≤ Real.log (W : ℝ) := by
      rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr hb1) (by exact_mod_cast hb.le))
    have hQ : |lambdaQ (roughQ N) b| ≤ Real.exp 8 * (Real.log (N : ℝ)) ^ 3 := by
      rw [abs_of_nonneg (lambdaQ_nonneg _ _)]
      exact lambdaQ_roughQ_le_exp8_log3 (by dsimp [N]; nlinarith) b
    exact (abs_sub _ _).trans (add_le_add hL hQ)
  have hsum_h : ‖∑ h ∈ Icc 1 H, (g (W * h + b) : ℂ) * eR (α * (h : ℝ))‖ ≤
      (N : ℝ) * (C_e * Real.exp (-c_e * (Real.log (N : ℝ)) ^ (1 / 10 : ℝ))) + |g b| := by
    have heq : eR ((α / (W : ℝ)) * (b : ℝ)) * ∑ h ∈ Icc 1 H, (g (W * h + b) : ℂ) * eR (α * (h : ℝ)) =
        (∑ n ∈ Icc 1 N, (if n % W = b then (g n : ℂ) * eR ((α / (W : ℝ)) * (n : ℝ)) else 0)) -
          (g b : ℂ) * eR ((α / (W : ℝ)) * (b : ℝ)) := by linear_combination -hsplit_ap
    rw [show ‖∑ h ∈ Icc 1 H, (g (W * h + b) : ℂ) * eR (α * (h : ℝ))‖ =
        ‖eR ((α / (W : ℝ)) * (b : ℝ)) * ∑ h ∈ Icc 1 H, (g (W * h + b) : ℂ) * eR (α * (h : ℝ))‖ by
        rw [norm_mul, norm_eR, one_mul], heq]
    calc _ ≤ ‖∑ n ∈ Icc 1 N, _‖ + ‖(g b : ℂ) * eR ((α / (W : ℝ)) * (b : ℝ))‖ := norm_sub_le _ _
      _ = ‖∑ n ∈ Icc 1 N, _‖ + |g b| := by rw [norm_mul, norm_eR, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := add_le_add hnorm_lhs le_rfl
  have hexp_mono : Real.exp (-c_e * (Real.log (N : ℝ)) ^ (1 / 10 : ℝ)) ≤
      Real.exp (-c_e * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ)) := Real.exp_le_exp.mpr (by
    have hHN : (H : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by dsimp [N]; nlinarith : H ≤ N)
    have h1 := Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H)))
      (Real.log_le_log hHpos hHN) (show (0 : ℝ) ≤ 1 / 10 by norm_num)
    nlinarith)
  have hNH : (N : ℝ) / (H : ℝ) ≤ 2 * (W : ℝ) := by
    rw [div_le_iff₀ hHpos]; dsimp [N]; push_cast
    have : (b : ℝ) ≤ (W : ℝ) := by exact_mod_cast hb.le
    nlinarith [show (1 : ℝ) ≤ (H : ℝ) by exact_mod_cast (by omega : 1 ≤ H)]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos]
  calc (H : ℝ)⁻¹ * ‖∑ h ∈ Icc 1 H, (g (W * h + b) : ℂ) * eR (α * (h : ℝ))‖
      ≤ (H : ℝ)⁻¹ * ((N : ℝ) * (C_e * Real.exp (-c_e * (Real.log (N : ℝ)) ^ (1 / 10 : ℝ))) + |g b|) :=
        mul_le_mul_of_nonneg_left hsum_h (by positivity)
    _ = ((N : ℝ) / (H : ℝ)) * (C_e * Real.exp (-c_e * (Real.log (N : ℝ)) ^ (1 / 10 : ℝ))) + |g b| / (H : ℝ) := by ring
    _ ≤ (2 * (W : ℝ)) * (C_e * Real.exp (-c_e * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ))) +
          (Real.log (W : ℝ) + Real.exp 8 * (Real.log (N : ℝ)) ^ 3) / (H : ℝ) := by
        exact add_le_add (mul_le_mul hNH (mul_le_mul_of_nonneg_left hexp_mono hC_e.le) (by positivity) (by positivity))
          (div_le_div_of_nonneg_right hgb hHpos.le)
    _ = _ := by ring

/-! ## Section 2: Unified B-Parameterized Propagation-Polarization-Clearing-Theorem A Pipeline -/

def pipeExpC (d : ℕ) : ℕ :=
  8 * (d + 1) + 6 * (d + 1) ^ 3 + 1

lemma latConst_mono {a b : ℕ} (hab : a ≤ b) : latConst a ≤ latConst b := by
  unfold latConst
  have h1 : Real.sqrt (a : ℝ) ≤ Real.sqrt (b : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hab)
  have h2 : (a.factorial : ℝ) ≤ (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hab
  have h3 : (2 : ℝ) ^ (a * (a - 1) / 2) ≤ (2 : ℝ) ^ (b * (b - 1) / 2) :=
    pow_le_pow_right₀ (by norm_num) (Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1)))
  exact mul_le_mul (mul_le_mul h1 h2 (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) h3 (by positivity) (by positivity)

lemma isLocQuad_insert_one {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ : ℝ}
    {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ) :
    IsLocQuad (insert (1 : ZMod P) S) ρ φ := fun x h₁ h₂ h₃ h =>
  hφ x h₁ h₂ h₃ fun ω₁ ω₂ ω₃ => mem_bohrSet.mpr fun ξ hξ =>
    mem_bohrSet.mp (h ω₁ ω₂ ω₃) ξ (mem_insert_of_mem hξ)

lemma inv_pow_le_div {B : ℝ} (c : ℝ) (hB1 : 1 ≤ B) (hc0 : 0 < c) (hcB : c ≤ B) (k : ℕ) :
    (B ^ (k + 1))⁻¹ ≤ (B ^ k)⁻¹ / c := by
  have hBpos : 0 < B := by linarith
  rw [le_div_iff₀ hc0, mul_comm, pow_succ', mul_inv, ← mul_assoc]
  calc c * B⁻¹ * (B ^ k)⁻¹ ≤ B * B⁻¹ * (B ^ k)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcB (inv_nonneg.mpr hBpos.le))
          (inv_nonneg.mpr (pow_nonneg hBpos.le k))
    _ = (B ^ k)⁻¹ := by rw [mul_inv_cancel₀ hBpos.ne', one_mul]

private lemma propagate_polarize_C {P : ℕ} [NeZero P] (S' : Finset (ZMod P)) (h1S : (1 : ZMod P) ∈ S')
    {ρ : ℝ} (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ' : IsLocQuad S' ρ φ)
    {B r ε_A Q₀ M_diag : ℝ} (hB10 : (10000000000 : ℝ) ≤ B) (hd'_leB : (S'.card : ℝ) ≤ B)
    (hr : 0 < r) (hr_le : r ≤ 5 * ρ) (hreg : IsRegularBohr S' r)
    (A : Finset (ZMod P)) (hAB : A ⊆ BohrSet S' r)
    (hεA0 : 0 < ε_A) (hεA1 : ε_A ≤ 1) (hQ0_1 : 1 ≤ Q₀) (_hMdiag0 : 0 < M_diag)
    (hAcard : ε_A * ((BohrSet S' r).card : ℝ) ≤ (A.card : ℝ))
    (hA : ∀ x ∈ A, ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Q₀ ∧ torusDist ((q : ℝ) * quadBracket φ x x) ≤ M_diag * r ^ 2)
    (hsmall : 16 * ((⌈16 / (ε_A / (2 * Q₀))⌉₊ : ℕ) : ℝ) * (M_diag * r ^ 2) ≤ 1)
    (hB_εA : B⁻¹ ≤ ε_A) (hB_Q0 : Q₀ ≤ B) (hB_r : B⁻¹ ≤ r) :
    let C := B ^ 20
    ∃ r₄ Q₄ M₄ : ℝ, 0 < r₄ ∧ r₄ ≤ 20 * ρ ∧ r₄ ≤ 1 / 4 ∧ 1 ≤ Q₄ ∧ 0 < M₄ ∧
      (C ^ 4)⁻¹ ≤ r₄ ∧ Q₄ ≤ C ^ 5 ∧ M₄ ≤ C ^ 10 ∧
      ∀ a ∈ BohrSet S' r₄, ∀ b ∈ BohrSet S' r₄,
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Q₄ ∧
          torusDist ((q : ℝ) * quadBracket φ a b) ≤ M₄ * bohrNorm S' a * bohrNorm S' b := by
  intro C
  have hd'1 : 1 ≤ S'.card := Finset.card_pos.mpr ⟨1, h1S⟩
  have hB1 : 1 ≤ B := le_trans (by norm_num) hB10
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hBC : B ≤ C := by dsimp [C]; exact le_self_pow₀ hB1 (by norm_num)
  have hC10 : (10000000000 : ℝ) ≤ C := hB10.trans hBC
  have hC1 : 1 ≤ C := hB1.trans hBC
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  obtain ⟨hr₃_pos, hr₃_le, hdiag₃⟩ := propagate_locQuad_bohr S' h1S hρ hφ' hr hr_le hreg A hAB
    hεA0 hεA1 hQ0_1 hAcard hA hsmall
  let α : ℝ := ε_A / (2 * Q₀)
  let r₃ : ℝ := (ε_A / (400 * (S'.card : ℝ))) * r
  let Q₃ : ℝ := 1500000000 * Q₀ / α ^ 5
  let M₃ : ℝ := 360000000 / (α ^ 4 * r₃ ^ 2)
  have hα_pos : 0 < α := div_pos hεA0 (by linarith)
  have h400S_pos : 0 < 400 * (S'.card : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hd'1)
  have hα_lo : (B ^ 3)⁻¹ ≤ α := by
    have h1 := inv_pow_le_div 2 hB1 (by norm_num) (by linarith only [hB10]) 2
    have h2 : (B ^ 2)⁻¹ / 2 = B⁻¹ / (2 * B) := by rw [pow_two, mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    exact h1.trans (h2.symm ▸ div_le_div₀ hεA0.le hB_εA (by linarith only [hQ0_1]) (by linarith only [hB_Q0]))
  have hr₃_lo : (B ^ 4)⁻¹ ≤ r₃ := by
    have h1 := inv_pow_le_div 400 hB1 (by norm_num) (by linarith only [hB10]) 2
    have h2 : (B ^ 2)⁻¹ / 400 = B⁻¹ / (400 * B) := by rw [pow_two, mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    have h3 : (B ^ 3)⁻¹ ≤ ε_A / (400 * (S'.card : ℝ)) :=
      h1.trans (h2.symm ▸ div_le_div₀ hεA0.le hB_εA h400S_pos (by linarith only [hd'_leB]))
    calc (B ^ 4)⁻¹ = (B ^ 3)⁻¹ * B⁻¹ := by rw [pow_succ, mul_inv]
      _ ≤ (ε_A / (400 * (S'.card : ℝ))) * r :=
          mul_le_mul h3 hB_r (inv_nonneg.mpr hBpos.le) (div_nonneg hεA0.le h400S_pos.le)
  have hQ₃_hi : Q₃ ≤ C := by
    have hα5 : (B ^ 15)⁻¹ ≤ α ^ 5 := by
      have h := pow_le_pow_left₀ (by positivity) hα_lo 5; rwa [inv_pow, ← pow_mul] at h
    have hQ17 : Q₃ ≤ B ^ 17 := by
      change 1500000000 * Q₀ / α ^ 5 ≤ B ^ 17; rw [div_le_iff₀ (pow_pos hα_pos 5)]
      calc 1500000000 * Q₀ ≤ B * B := mul_le_mul (by linarith only [hB10]) hB_Q0 (by linarith only [hQ0_1]) hBpos.le
        _ = B ^ 17 * (B ^ 15)⁻¹ := by
            rw [show (17 : ℕ) = 2 + 15 by rfl, pow_add, mul_assoc, mul_inv_cancel₀ (pow_pos hBpos 15).ne', mul_one, sq]
        _ ≤ B ^ 17 * α ^ 5 := mul_le_mul_of_nonneg_left hα5 (pow_nonneg hBpos.le 17)
    exact hQ17.trans (pow_le_pow_right₀ hB1 (by norm_num : 17 ≤ 20))
  have hM₃_hi : M₃ ≤ C ^ 2 := by
    have hα4 : (B ^ 12)⁻¹ ≤ α ^ 4 := by
      have h := pow_le_pow_left₀ (by positivity) hα_lo 4; rwa [inv_pow, ← pow_mul] at h
    have hr32 : (B ^ 8)⁻¹ ≤ r₃ ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hr₃_lo 2; rwa [inv_pow, ← pow_mul] at h
    have hM21 : M₃ ≤ B ^ 21 := by
      change 360000000 / (α ^ 4 * r₃ ^ 2) ≤ B ^ 21; rw [div_le_iff₀ (mul_pos (pow_pos hα_pos 4) (sq_pos_of_pos hr₃_pos))]
      calc (360000000 : ℝ) ≤ B := by linarith only [hB10]
        _ = B ^ 21 * ((B ^ 12)⁻¹ * (B ^ 8)⁻¹) := by
            rw [← mul_inv, ← pow_add, show (21 : ℕ) = 1 + (12 + 8) by rfl, pow_add, pow_one,
              mul_assoc, mul_inv_cancel₀ (pow_pos hBpos _).ne', mul_one]
        _ ≤ B ^ 21 * (α ^ 4 * r₃ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hα4 hr32 (by positivity) (by positivity)) (pow_nonneg hBpos.le 21)
    exact hM21.trans (by dsimp [C]; rw [← pow_mul]; exact pow_le_pow_right₀ hB1 (by norm_num))
  have hQ₃_1 : 1 ≤ Q₃ := by
    have hα1 : α ≤ 1 := by change ε_A / (2 * Q₀) ≤ 1; rw [div_le_one (by linarith only [hQ0_1])]; linarith only [hεA1, hQ0_1]
    have hα5 : α ^ 5 ≤ 1 := pow_le_one₀ hα_pos.le hα1
    change 1 ≤ 1500000000 * Q₀ / α ^ 5; rw [one_le_div (pow_pos hα_pos 5)]; linarith only [hQ0_1, hα5]
  have hM₃_pos : 0 < M₃ := div_pos (by norm_num) (mul_pos (pow_pos hα_pos 4) (sq_pos_of_pos hr₃_pos))
  obtain ⟨hr₄_pos, hr₄_ρ, hr₄_4, hbil₄⟩ :=
    polarize_locQuad_bohr S' h1S hρ hφ' hr₃_pos hr₃_le hQ₃_1 hM₃_pos hdiag₃
  let α₄ : ℝ := 1 / Q₃ ^ 2
  let r₄ : ℝ := min (r₃ / 3) (min (1 / 4) (1 / Real.sqrt (16 * ((⌈16 / α₄⌉₊ : ℕ) : ℝ) * (18 * Q₃ * M₃) + 1)))
  let Q₄ : ℝ := 68 * Q₃ ^ 4
  let M₄ : ℝ := 27000 * Q₃ ^ 7 * M₃
  refine ⟨r₄, Q₄, M₄, hr₄_pos, hr₄_ρ, hr₄_4, ?_, ?_, ?_, ?_, ?_, hbil₄⟩
  · have : 1 ≤ Q₃ ^ 4 := one_le_pow₀ hQ₃_1; change 1 ≤ 68 * Q₃ ^ 4; linarith only [this]
  · exact mul_pos (mul_pos (by norm_num) (pow_pos (by linarith only [hQ₃_1]) 7)) hM₃_pos
  · refine le_min ?_ (le_min ?_ ?_)
    · have hr3C : C⁻¹ ≤ r₃ := (inv_anti₀ (pow_pos hBpos 4) (pow_le_pow_right₀ hB1 (by norm_num : 4 ≤ 20))).trans hr₃_lo
      exact (inv_anti₀ (pow_pos hCpos 2) (pow_le_pow_right₀ hC1 (by norm_num : 2 ≤ 4))).trans
        ((inv_pow_le_div 3 hC1 (by norm_num) (by linarith only [hC10]) 1).trans
          (by rw [pow_one]; exact div_le_div_of_nonneg_right hr3C (by norm_num)))
    · rw [one_div]; exact inv_anti₀ (by norm_num)
        ((by linarith only [hC10] : (4 : ℝ) ≤ C).trans (le_self_pow₀ hC1 (by norm_num)))
    · have hrad_pos : 0 < 16 * ((⌈16 / α₄⌉₊ : ℕ) : ℝ) * (18 * Q₃ * M₃) + 1 := by positivity
      rw [one_div]; refine inv_anti₀ (Real.sqrt_pos.mpr hrad_pos) (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
      have hceil : ((⌈16 / α₄⌉₊ : ℕ) : ℝ) ≤ C ^ 3 := by
        have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 16 / α₄ by dsimp [α₄]; positivity)
        have h16 : 16 / α₄ ≤ 16 * C ^ 2 := by
          change 16 / (1 / Q₃ ^ 2) ≤ 16 * C ^ 2; rw [div_div_eq_mul_div, div_one]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hQ₃_1]) hQ₃_hi 2) (by norm_num)
        have hC2 : (1 : ℝ) ≤ C ^ 2 := one_le_pow₀ hC1
        calc ((⌈16 / α₄⌉₊ : ℕ) : ℝ) ≤ 17 * C ^ 2 := by linarith only [hlt, h16, hC2]
          _ ≤ C * C ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hC10]) (by positivity)
          _ = C ^ 3 := by ring
      have h6 : 16 * ((⌈16 / α₄⌉₊ : ℕ) : ℝ) * (18 * Q₃ * M₃) ≤ 288 * C ^ 6 := by
        have h1 : ((⌈16 / α₄⌉₊ : ℕ) : ℝ) * Q₃ * M₃ ≤ C ^ 6 := by
          calc _ ≤ (C ^ 3 * C) * C ^ 2 := by gcongr
            _ = C ^ 6 := by ring
        linarith only [h1]
      have h16 : (1 : ℝ) ≤ C ^ 6 := one_le_pow₀ hC1
      calc 16 * ((⌈16 / α₄⌉₊ : ℕ) : ℝ) * (18 * Q₃ * M₃) + 1 ≤ 289 * C ^ 6 := by linarith only [h6, h16]
        _ ≤ C * C ^ 6 := mul_le_mul_of_nonneg_right (by linarith only [hC10]) (by positivity)
        _ ≤ C ^ 8 := by rw [← pow_succ']; exact pow_le_pow_right₀ hC1 (by norm_num)
        _ = (C ^ 4) ^ 2 := by ring
  · calc 68 * Q₃ ^ 4 ≤ C * C ^ 4 := mul_le_mul (by linarith only [hC10]) (pow_le_pow_left₀ (by linarith only [hQ₃_1]) hQ₃_hi 4) (by positivity) hCpos.le
      _ = C ^ 5 := by ring
  · calc 27000 * Q₃ ^ 7 * M₃ ≤ (C * C ^ 7) * C ^ 2 :=
          mul_le_mul (mul_le_mul (by linarith only [hC10]) (pow_le_pow_left₀ (by linarith only [hQ₃_1]) hQ₃_hi 7) (by positivity) hCpos.le)
            hM₃_hi hM₃_pos.le (by positivity)
      _ = C ^ 10 := by ring

lemma corr_le_of_dense_diag_B {P H d : ℕ} [NeZero P] (hPp : P.Prime) (hH : 1 ≤ H)
    (S : Finset (ZMod P)) (hSd : S.card ≤ d) {ρ ρ_c κ : ℝ}
    (hρ : 0 < ρ) (hρc : 0 < ρ_c) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hρ_supp : ρ_c * (1 + κ) ≤ 2 * ρ)
    (hρ_hi : ρ ≤ 1 / 50) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ) (t : ZMod P)
    (f : ℕ → ℝ) {L₁ E_exp ε_tgt B : ℝ} (hL₁ : 1 ≤ L₁) (hE_nn : 0 ≤ E_exp) (hε_tgt : 0 < ε_tgt)
    (hf_L1 : (H : ℝ)⁻¹ * ∑ h ∈ Icc 1 H, |f h| ≤ L₁)
    (hExp : ∀ α : ℝ, ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (f h : ℂ) * eR (α * (h : ℝ))‖ ≤ E_exp)
    (hB10 : (10000000000 : ℝ) ≤ B)
    (hB_ρ : B⁻¹ ≤ ρ) (hB_dCL : ((d + 1 : ℕ) : ℝ) * latConst (d + 1) ≤ B)
    (hB_κ : (3 / κ) ^ S.card ≤ B) (hB_L1 : L₁ / ε_tgt ≤ B)
    (hB_P : (B ^ 20) ^ pipeExpC d < (P : ℝ)) (hB_exp : (B ^ 20) ^ pipeExpC d * E_exp ≤ ε_tgt / 8)
    {r ε_A Q₀ M_diag : ℝ} (hr : 0 < r) (hr_le : r ≤ 5 * ρ)
    (hreg : IsRegularBohr (insert (1 : ZMod P) S) r)
    (A : Finset (ZMod P)) (hAB : A ⊆ BohrSet (insert (1 : ZMod P) S) r)
    (hεA0 : 0 < ε_A) (hεA1 : ε_A ≤ 1) (hQ0_1 : 1 ≤ Q₀) (hMdiag0 : 0 < M_diag)
    (hAcard : ε_A * ((BohrSet (insert (1 : ZMod P) S) r).card : ℝ) ≤ (A.card : ℝ))
    (hA : ∀ x ∈ A, ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Q₀ ∧ torusDist ((q : ℝ) * quadBracket φ x x) ≤ M_diag * r ^ 2)
    (hsmall : 16 * ((⌈16 / (ε_A / (2 * Q₀))⌉₊ : ℕ) : ℝ) * (M_diag * r ^ 2) ≤ 1)
    (hB_εA : B⁻¹ ≤ ε_A) (hB_Q0 : Q₀ ≤ B) (_hB_Mdiag : M_diag ≤ B) (hB_r : B⁻¹ ≤ r) :
    ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
        (f h : ℂ) * (bohrCutoff S ρ_c κ ((h : ZMod P) - t) : ℂ) * eR (φ ((h : ZMod P) - t))‖ ≤
      ε_tgt / 4 := by
  set S' := insert (1 : ZMod P) S
  have h1S : (1 : ZMod P) ∈ S' := mem_insert_self 1 S
  have hd'1 : 1 ≤ S'.card := Finset.card_pos.mpr ⟨1, h1S⟩
  have hd'_le : S'.card ≤ d + 1 := (Finset.card_insert_le 1 S).trans (Nat.add_le_add_right hSd 1)
  have hB1 : 1 ≤ B := le_trans (by norm_num) hB10
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  set C : ℝ := B ^ 20
  have hBC : B ≤ C := by dsimp [C]; exact le_self_pow₀ hB1 (by norm_num)
  have hC10 : (10000000000 : ℝ) ≤ C := hB10.trans hBC
  have hC1 : 1 ≤ C := hB1.trans hBC
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hd'CL_leB : (S'.card : ℝ) * latConst S'.card ≤ B :=
    (mul_le_mul (by exact_mod_cast hd'_le) (latConst_mono hd'_le) (latConst_pos hd'1).le (Nat.cast_nonneg _)).trans hB_dCL
  have hd'CL_leC : (S'.card : ℝ) * latConst S'.card ≤ C := hd'CL_leB.trans hBC
  have hd'_leB : (S'.card : ℝ) ≤ B :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (latConst_ge_one hd'1)).trans hd'CL_leB
  have hφ' : IsLocQuad S' ρ φ := isLocQuad_insert_one hφ
  obtain ⟨r₄, Q₄, M₄, hr₄_pos, hr₄_ρ, hr₄_4, hQ₄_1, hM₄_pos, hr₄_lo, hQ₄_hi, hM₄_hi, hbil₄⟩ :=
    propagate_polarize_C S' h1S hρ hφ' hB10 hd'_leB hr hr_le hreg A hAB
      hεA0 hεA1 hQ0_1 hMdiag0 hAcard hA hsmall hB_εA hB_Q0 hB_r
  let ε_cl : ℝ := ε_tgt / (16 * Real.pi * L₁)
  have hε_cl_pos : 0 < ε_cl := div_pos hε_tgt (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith only [hL₁]))
  have hε_cl_lo : C⁻¹ ≤ ε_cl := by
    have hB2 : (B ^ 2)⁻¹ ≤ ε_cl := by
      have hpi : 16 * Real.pi ≤ 64 := by linarith [Real.pi_lt_four]
      change (B ^ 2)⁻¹ ≤ ε_tgt / (16 * Real.pi * L₁)
      rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith only [hL₁]))]
      calc (B ^ 2)⁻¹ * (16 * Real.pi * L₁) ≤ (B ^ 2)⁻¹ * (B * L₁) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [hpi, hB10]) (by linarith only [hL₁])) (by positivity)
        _ = B⁻¹ * L₁ := by rw [sq, mul_inv, mul_assoc, ← mul_assoc B⁻¹ B L₁, inv_mul_cancel₀ hBpos.ne', one_mul]
        _ ≤ ε_tgt := by have := (div_le_iff₀ hε_tgt).mp hB_L1; rw [inv_mul_le_iff₀ hBpos]; linarith only [this]
    exact (inv_anti₀ (pow_pos hBpos 2) (pow_le_pow_right₀ hB1 (by norm_num : 2 ≤ 20))).trans hB2
  obtain ⟨hr₅_pos, hr₅_ρ, _, Q_star, hQ1, hQ_le, hQ_small⟩ :=
    clearing_denominators_locQuad hPp.two_le S' h1S hρ hφ' hr₄_pos hr₄_ρ hr₄_4 hQ₄_1 hM₄_pos hε_cl_pos hbil₄
  let r₅ : ℝ := min (min (r₄ / (4 * (S'.card : ℝ) * latConst S'.card))
      (10 * ρ / (4 * (S'.card : ℝ) * latConst S'.card)))
    (min (ρ / 2) (Real.sqrt (ε_cl / (2 * ((S'.card : ℝ) ^ 2) * (latConst S'.card) ^ 2 * M₄))))
  have hdCL_pos : 0 < 4 * (S'.card : ℝ) * latConst S'.card :=
    mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hd'1)) (latConst_pos hd'1)
  have hC_ρ : C⁻¹ ≤ ρ := (inv_anti₀ hBpos hBC).trans hB_ρ
  have hr₅_lo : (C ^ 7)⁻¹ ≤ r₅ := by
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · have h1 : (C ^ 6)⁻¹ ≤ (C ^ 4)⁻¹ / (4 * C) := by
        calc (C ^ 6)⁻¹ ≤ (C ^ 5)⁻¹ / 4 := inv_pow_le_div 4 hC1 (by norm_num) (by linarith only [hC10]) 5
          _ = (C ^ 4)⁻¹ / (4 * C) := by rw [pow_succ, mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      exact (inv_anti₀ (pow_pos hCpos 6) (pow_le_pow_right₀ hC1 (by norm_num : 6 ≤ 7))).trans
        (h1.trans (div_le_div₀ hr₄_pos.le hr₄_lo hdCL_pos (by linarith only [hd'CL_leC])))
    · have h1 : (C ^ 2)⁻¹ = (10 * C⁻¹) / (10 * C) := by field_simp [hCpos.ne']
      exact (inv_anti₀ (pow_pos hCpos 2) (pow_le_pow_right₀ hC1 (by norm_num : 2 ≤ 7))).trans
        (h1.symm ▸ div_le_div₀ (by linarith only [hρ]) (by linarith only [hC_ρ]) hdCL_pos (by linarith only [hd'CL_leC, hCpos]))
    · exact (inv_anti₀ (pow_pos hCpos 2) (pow_le_pow_right₀ hC1 (by norm_num : 2 ≤ 7))).trans
        ((inv_pow_le_div 2 hC1 (by norm_num) (by linarith only [hC10]) 1).trans (by rw [pow_one]; linarith only [hC_ρ]))
    · rw [Real.le_sqrt (by positivity) (by positivity)]
      have h1 : (C ^ 14)⁻¹ ≤ C⁻¹ / (2 * C ^ 2 * C ^ 10) := by
        calc (C ^ 14)⁻¹ ≤ (C ^ 13)⁻¹ / 2 := inv_pow_le_div 2 hC1 (by norm_num) (by linarith only [hC10]) 13
          _ = C⁻¹ / (2 * C ^ 2 * C ^ 10) := by field_simp [hCpos.ne']
      have hsq : (S'.card : ℝ) ^ 2 * (latConst S'.card) ^ 2 ≤ C ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (latConst_pos hd'1).le) hd'CL_leC 2
      have hden : 2 * (S'.card : ℝ) ^ 2 * (latConst S'.card) ^ 2 * M₄ ≤ 2 * C ^ 2 * C ^ 10 := by
        calc _ = (2 * ((S'.card : ℝ) ^ 2 * (latConst S'.card) ^ 2)) * M₄ := by ring
          _ ≤ (2 * C ^ 2) * C ^ 10 := mul_le_mul (by linarith only [hsq]) hM₄_hi hM₄_pos.le (by positivity)
          _ = _ := by ring
      have hden4_pos : 0 < 2 * (S'.card : ℝ) ^ 2 * (latConst S'.card) ^ 2 * M₄ :=
        mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (Nat.cast_pos.mpr hd'1)))
          (sq_pos_of_pos (latConst_pos hd'1))) hM₄_pos
      rw [inv_pow, ← pow_mul]
      exact h1.trans (div_le_div₀ hε_cl_pos.le hε_cl_lo hden4_pos hden)
  have hQ_C : (Q_star : ℝ) ≤ C ^ (5 * (d + 1) ^ 2) := by
    calc (Q_star : ℝ) ≤ Q₄ ^ (S'.card ^ 2) := hQ_le
      _ ≤ (C ^ 5) ^ (S'.card ^ 2) := pow_le_pow_left₀ (by linarith only [hQ₄_1]) hQ₄_hi _
      _ = C ^ (5 * S'.card ^ 2) := by rw [← pow_mul]
      _ ≤ C ^ (5 * (d + 1) ^ 2) := pow_le_pow_right₀ hC1 (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hd'_le 2))
  have hmult_C : (2 / r₅) ^ S'.card * (3 * (Q_star : ℝ)) ^ S'.card * (3 / κ) ^ S.card ≤ C ^ pipeExpC d := by
    have h2r : 2 / r₅ ≤ C ^ 8 := by
      rw [div_le_iff₀ hr₅_pos]
      calc (2 : ℝ) ≤ C := by linarith only [hC10]
        _ = C ^ 8 * (C ^ 7)⁻¹ := by field_simp [hCpos.ne']
        _ ≤ C ^ 8 * r₅ := mul_le_mul_of_nonneg_left hr₅_lo (by positivity)
    have h3Q : 3 * (Q_star : ℝ) ≤ C ^ (6 * (d + 1) ^ 2) := by
      have h1 : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow 2 (d + 1) (Nat.succ_pos d)
      calc 3 * (Q_star : ℝ) ≤ C * C ^ (5 * (d + 1) ^ 2) := mul_le_mul (by linarith only [hC10]) hQ_C (Nat.cast_nonneg _) hCpos.le
        _ = C ^ (5 * (d + 1) ^ 2 + 1) := by rw [← pow_succ']
        _ ≤ C ^ (6 * (d + 1) ^ 2) := pow_le_pow_right₀ hC1 (by
            have : 6 * (d + 1) ^ 2 = 5 * (d + 1) ^ 2 + (d + 1) ^ 2 := by ring
            omega)
    have hp1 : (2 / r₅) ^ S'.card ≤ (C ^ 8) ^ (d + 1) :=
      (pow_le_pow_left₀ (by positivity) h2r _).trans (pow_le_pow_right₀ (one_le_pow₀ hC1) hd'_le)
    have hp2 : (3 * (Q_star : ℝ)) ^ S'.card ≤ (C ^ (6 * (d + 1) ^ 2)) ^ (d + 1) :=
      (pow_le_pow_left₀ (by positivity) h3Q _).trans (pow_le_pow_right₀ (one_le_pow₀ hC1) hd'_le)
    calc _ ≤ ((C ^ 8) ^ (d + 1) * (C ^ (6 * (d + 1) ^ 2)) ^ (d + 1)) * C :=
          mul_le_mul (mul_le_mul hp1 hp2 (by positivity) (by positivity)) (hB_κ.trans hBC) (by positivity) (by positivity)
      _ = C ^ pipeExpC d := by
          rw [← pow_mul C 8 (d + 1), ← pow_mul C (6 * (d + 1) ^ 2) (d + 1), ← pow_add, ← pow_succ]
          congr 1; dsimp [pipeExpC]; ring
  have hQP : Q_star < P := by
    have hle : 5 * (d + 1) ^ 2 ≤ pipeExpC d := by
      have h23 : (d + 1) ^ 2 ≤ (d + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos d) (by norm_num)
      dsimp [pipeExpC]; omega
    exact_mod_cast (lt_of_le_of_lt (hQ_C.trans (pow_le_pow_right₀ hC1 hle)) hB_P)
  have hA := locQuad_corr_le_of_bilinear_small hPp hH S hρ hρc hκ0 hκ1 hρ_supp hφ t hQ1 hQP
    hr₅_pos hr₅_ρ (by linarith only [hr₅_ρ, hρ_hi]) hε_cl_pos.le hQ_small f hE_nn hExp
  have herr1 : 2 * Real.pi * ε_cl * ((H : ℝ)⁻¹ * ∑ h ∈ Icc 1 H, |f h|) ≤ ε_tgt / 8 := by
    calc _ ≤ 2 * Real.pi * ε_cl * L₁ := mul_le_mul_of_nonneg_left hf_L1 (by positivity)
      _ = ε_tgt / 8 := by dsimp [ε_cl]; field_simp [Real.pi_pos.ne', (by linarith only [hL₁] : L₁ ≠ 0)]; ring
  have herr2 : (2 / r₅) ^ S'.card * (3 * (Q_star : ℝ)) ^ S'.card * (3 / κ) ^ S.card * E_exp ≤ ε_tgt / 8 :=
    (mul_le_mul_of_nonneg_right hmult_C hE_nn).trans hB_exp
  exact hA.trans (by linarith only [herr1, herr2])

end

end MrtTt2018
