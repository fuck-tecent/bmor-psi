import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1Case1Slice

/-!
Layer 2D Part 4B (`BfiS1Case2Prep`):
Shared algebraic, geometric, and smooth-dyadic primitives for BOTH Case 2A (`3/7 ≤ ln ≤ 0.49`)
and Case 2B (`0.49 ≤ ln ≤ 1/2`):
1. `s1InvPhaseBfi_case2_mul_conj`: exact cross-coprime conjugate phase product over `M = k₁ * g₂ * v₁ * v₂`,
2. `case2_block_four_box_split`: 4-box `(3/2)` ratio split of any cross-coprime block `C_i`
   into sub-blocks `B_{a,b}` with `r₁' ∈ [A₁, (3/2) A₁]` and `r₂'' ∈ [A₂, (3/2) A₂]`,
3. `case2_subblock_gcd_bucket`: exact `(g₁, g₂)` gcd-fibering + `finset_fiber_bucket` packaging of
   `S_blk ×ˢ S_blk` into injective `Pairs_b ⊆ [U₀, 4 U₀]²` with `r_f p ∈ [R₀, 16 R₀]`,
   `s_base p ∈ [S₀_base, 16 S₀_base]`, and `r_f p * s_base p = (g₁ * g₂) * p.1 * p.2`,
4. `s1_shifted_kloosterman_smooth_dyadic_decomp`: shifted smooth-dyadic Poisson tail decomposition
   for Case 2B (`s1_shifted_b_poisson_kloosterman`).
-/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Bfi47Spec.Exc Bfi47Spec.Weighted Bfi47Spec.Watt Bfi47Spec.Sparse Bfi47Spec.Bilinear

noncomputable section

/-! ### 1. Exact cross-coprime conjugate phase identity (`s1InvPhaseBfi_case2_mul_conj`) -/

/-- Exact Case 2A/2B conjugate phase product for cross-coprime `(g₁ u₁, g₂ v₁)` and `(g₁ u₂, g₂ v₂)`:
when `(g₁ * u₁ * u₂).Coprime (g₂ * v₁ * v₂)`, the product of the two `s1InvPhaseBfi` factors on
moduli `k₁ * (g₂ * v₁)` and `k₁ * (g₂ * v₂)` combines identically into a single `s1InvPhaseBfi`
on `M = k₁ * (g₂ * v₁ * v₂)` with denominator `(g₁ * u₁ * u₂) * k₂` and numerator
`N * ((u₂ * v₂) * h₁ - (u₁ * v₁) * h₂)`! -/
theorem s1InvPhaseBfi_case2_mul_conj {k₁ k₂ g₁ u₁ u₂ g₂ v₁ v₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hg₂ : 1 ≤ g₂) (hv₁ : 1 ≤ v₁) (hv₂ : 1 ≤ v₂)
    (hcross : (g₁ * u₁ * u₂).Coprime (g₂ * v₁ * v₂)) (N h₁ h₂ : ℤ) :
    s1InvPhaseBfi (k₁ * (g₂ * v₁)) ((g₁ * u₁) * k₂) (N * h₁) *
      starRingEnd ℂ (s1InvPhaseBfi (k₁ * (g₂ * v₂)) ((g₁ * u₂) * k₂) (N * h₂)) =
    if (g₁ * u₁ * u₂).Coprime k₁ then
      s1InvPhaseBfi (k₁ * (g₂ * v₁ * v₂)) ((g₁ * u₁ * u₂) * k₂)
        (N * (((u₂ * v₂ : ℕ) : ℤ) * h₁ - ((u₁ * v₁ : ℕ) : ℤ) * h₂))
    else 0 := by
  have hM1 : 1 ≤ k₁ * (g₂ * v₁) := Nat.mul_pos hk₁ (Nat.mul_pos hg₂ hv₁)
  have hM2 : 1 ≤ k₁ * (g₂ * v₂) := Nat.mul_pos hk₁ (Nat.mul_pos hg₂ hv₂)
  have hM : 1 ≤ k₁ * (g₂ * v₁ * v₂) := Nat.mul_pos hk₁ (Nat.mul_pos (Nat.mul_pos hg₂ hv₁) hv₂)
  by_cases hcop_k : (g₁ * u₁ * u₂).Coprime k₁
  · rw [ite_eq_left hcop_k]
    by_cases hk2 : k₂.Coprime (k₁ * (g₂ * v₁ * v₂))
    · have hcop_tot : (g₁ * u₁ * u₂ * k₂).Coprime (k₁ * (g₂ * v₁ * v₂)) :=
        (hcop_k.mul_right hcross).mul_left hk2
      have hcop1 : ((g₁ * u₁) * k₂).Coprime (v₂ * (k₁ * (g₂ * v₁))) := by
        rw [show v₂ * (k₁ * (g₂ * v₁)) = k₁ * (g₂ * v₁ * v₂) by ring]
        exact hcop_tot.coprime_dvd_left ⟨u₂, by ring⟩
      have hcop2 : ((g₁ * u₂) * k₂).Coprime (v₁ * (k₁ * (g₂ * v₂))) := by
        rw [show v₁ * (k₁ * (g₂ * v₂)) = k₁ * (g₂ * v₁ * v₂) by ring]
        exact hcop_tot.coprime_dvd_left ⟨u₁, by ring⟩
      have h1 : s1InvPhaseBfi (k₁ * (g₂ * v₁)) ((g₁ * u₁) * k₂) (N * h₁) =
          s1InvPhaseBfi (k₁ * (g₂ * v₁ * v₂)) ((g₁ * u₁) * k₂) (N * ((v₂ : ℤ) * h₁)) := by
        have hs := s1InvPhaseBfi_cancel_gcd hv₂ hM1 hcop1 (N * h₁)
        rw [show v₂ * (k₁ * (g₂ * v₁)) = k₁ * (g₂ * v₁ * v₂) by ring,
            show (v₂ : ℤ) * (N * h₁) = N * ((v₂ : ℤ) * h₁) by ring] at hs
        exact hs.symm
      have h2 : s1InvPhaseBfi (k₁ * (g₂ * v₂)) ((g₁ * u₂) * k₂) (N * h₂) =
          s1InvPhaseBfi (k₁ * (g₂ * v₁ * v₂)) ((g₁ * u₂) * k₂) (N * ((v₁ : ℤ) * h₂)) := by
        have hs := s1InvPhaseBfi_cancel_gcd hv₁ hM2 hcop2 (N * h₂)
        rw [show v₁ * (k₁ * (g₂ * v₂)) = k₁ * (g₂ * v₁ * v₂) by ring,
            show (v₁ : ℤ) * (N * h₂) = N * ((v₁ : ℤ) * h₂) by ring] at hs
        exact hs.symm
      rw [h1, h2, s1InvPhaseBfi_mul_conj_lcm hM hcop_tot N ((v₂ : ℤ) * h₁) ((v₁ : ℤ) * h₂)]
      congr 1; push_cast; ring
    · have hR0 : s1InvPhaseBfi (k₁ * (g₂ * v₁ * v₂)) ((g₁ * u₁ * u₂) * k₂)
          (N * (((u₂ * v₂ : ℕ) : ℤ) * h₁ - ((u₁ * v₁ : ℕ) : ℤ) * h₂)) = 0 :=
        s1InvPhaseBfi_eq_zero_of_not_coprime _ (fun hc => hk2 ((Nat.coprime_mul_iff_left.mp hc).2))
      rw [hR0]
      by_cases hk2_1 : k₂.Coprime (k₁ * (g₂ * v₁))
      · have hk2_v2 : ¬ k₂.Coprime v₂ := fun hv => hk2 (by
          rw [show k₁ * (g₂ * v₁ * v₂) = (k₁ * (g₂ * v₁)) * v₂ by ring]
          exact hk2_1.mul_right hv)
        have hnc2 : ¬ ((g₁ * u₂) * k₂).Coprime (k₁ * (g₂ * v₂)) := fun hc =>
          hk2_v2 ((Nat.coprime_mul_iff_left.mp hc).2.coprime_dvd_right ⟨k₁ * g₂, by ring⟩)
        rw [s1InvPhaseBfi_eq_zero_of_not_coprime _ hnc2, (starRingEnd ℂ).map_zero, mul_zero]
      · have hnc1 : ¬ ((g₁ * u₁) * k₂).Coprime (k₁ * (g₂ * v₁)) := fun hc =>
          hk2_1 ((Nat.coprime_mul_iff_left.mp hc).2)
        rw [s1InvPhaseBfi_eq_zero_of_not_coprime _ hnc1, zero_mul]
  · rw [ite_eq_right hcop_k]
    by_cases h1 : (g₁ * u₁).Coprime k₁
    · have hu2 : ¬ u₂.Coprime k₁ := fun hu => hcop_k (h1.mul_left hu)
      have hnc2 : ¬ ((g₁ * u₂) * k₂).Coprime (k₁ * (g₂ * v₂)) := fun hc =>
        hu2 ((Nat.coprime_mul_iff_left.mp hc).1.coprime_dvd_left (dvd_mul_left u₂ g₁) |>.coprime_dvd_right (dvd_mul_right k₁ _))
      rw [s1InvPhaseBfi_eq_zero_of_not_coprime _ hnc2, (starRingEnd ℂ).map_zero, mul_zero]
    · have hnc1 : ¬ ((g₁ * u₁) * k₂).Coprime (k₁ * (g₂ * v₁)) := fun hc =>
        h1 ((Nat.coprime_mul_iff_left.mp hc).1.coprime_dvd_right (dvd_mul_right k₁ _))
      rw [s1InvPhaseBfi_eq_zero_of_not_coprime _ hnc1, zero_mul]

/-! ### 2. 4-box `(3/2)` ratio split of any cross-coprime block `C_i` -/

/-- Exact 4-box split of a cross-coprime block `C` (`r₁' ∈ [L₁, 2 L₁]`, `r₂'' ∈ [L₂, 2 L₂]`) into
4 disjoint sub-blocks `B (a, b)` with `r₁' ∈ [A₁ a, (3/2) * A₁ a]` and `r₂'' ∈ [A₂ b, (3/2) * A₂ b]`,
giving `‖∑ p ∈ C, f p‖^2 ≤ 4 * ∑ idx : Fin 2 × Fin 2, ‖∑ p ∈ B idx, f p‖^2`! -/
theorem case2_block_four_box_split {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (C : Finset (ℕ × ℕ))
    (hC : ∀ p ∈ C, L₁ ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * L₁ ∧ L₂ ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * L₂) :
    ∃ (B : Fin 2 × Fin 2 → Finset (ℕ × ℕ)) (A₁ A₂ : Fin 2 → ℝ),
      (∀ idx, B idx ⊆ C) ∧
      (∀ a, L₁ ≤ A₁ a ∧ A₁ a ≤ (3 / 2 : ℝ) * L₁) ∧
      (∀ b, L₂ ≤ A₂ b ∧ A₂ b ≤ (3 / 2 : ℝ) * L₂) ∧
      (∀ idx, ∀ p ∈ B idx,
        A₁ idx.1 ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ (3 / 2 : ℝ) * A₁ idx.1 ∧
        A₂ idx.2 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ (3 / 2 : ℝ) * A₂ idx.2) ∧
      (∀ f : ℕ × ℕ → ℂ, ‖∑ p ∈ C, f p‖ ^ 2 ≤ 4 * ∑ idx : Fin 2 × Fin 2, ‖∑ p ∈ B idx, f p‖ ^ 2) := by
  let A₁ : Fin 2 → ℝ := fun a => if a.val = 0 then L₁ else (3 / 2 : ℝ) * L₁
  let A₂ : Fin 2 → ℝ := fun b => if b.val = 0 then L₂ else (3 / 2 : ℝ) * L₂
  let B : Fin 2 × Fin 2 → Finset (ℕ × ℕ) := fun idx =>
    C.filter fun p =>
      (if idx.1.val = 0 then (p.1 : ℝ) ≤ (3 / 2 : ℝ) * L₁ else (3 / 2 : ℝ) * L₁ < (p.1 : ℝ)) ∧
      (if idx.2.val = 0 then (p.2 : ℝ) ≤ (3 / 2 : ℝ) * L₂ else (3 / 2 : ℝ) * L₂ < (p.2 : ℝ))
  refine ⟨B, A₁, A₂, fun _ => Finset.filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · intro a; dsimp only [A₁]; split_ifs <;> exact ⟨by linarith only [hL₁], by linarith only [hL₁]⟩
  · intro b; dsimp only [A₂]; split_ifs <;> exact ⟨by linarith only [hL₂], by linarith only [hL₂]⟩
  · intro ⟨a, b⟩ p hp
    obtain ⟨hpC, h1, h2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1_lo, hp1_hi, hp2_lo, hp2_hi⟩ := hC p hpC
    dsimp only [A₁, A₂]
    constructor
    · split_ifs at h1 ⊢ <;> linarith only [hp1_lo, h1]
    constructor
    · split_ifs at h1 ⊢ <;> linarith only [hp1_hi, h1, hL₁]
    constructor
    · split_ifs at h2 ⊢ <;> linarith only [hp2_lo, h2]
    · split_ifs at h2 ⊢ <;> linarith only [hp2_hi, h2, hL₂]
  · intro f
    have hdisj : Pairwise fun idx₁ idx₂ : Fin 2 × Fin 2 => Disjoint (B idx₁) (B idx₂) := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hne
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨_, h1a, h1b⟩ := Finset.mem_filter.mp hp1
      obtain ⟨_, h2a, h2b⟩ := Finset.mem_filter.mp hp2
      by_cases ha : a₁ = a₂
      · subst ha
        have hb : b₁ ≠ b₂ := fun h => hne (Prod.ext rfl h)
        fin_cases b₁ <;> fin_cases b₂ <;> simp at hb h1b h2b <;> linarith
      · fin_cases a₁ <;> fin_cases a₂ <;> simp at ha h1a h2a <;> linarith
    have hunion : (Finset.univ : Finset (Fin 2 × Fin 2)).biUnion B = C := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B, Finset.mem_filter]
      constructor
      · rintro ⟨_, hpC, _⟩; exact hpC
      · intro hpC
        by_cases h1 : (p.1 : ℝ) ≤ (3 / 2 : ℝ) * L₁ <;> by_cases h2 : (p.2 : ℝ) ≤ (3 / 2 : ℝ) * L₂
        · exact ⟨(0, 0), hpC, by simp [h1], by simp [h2]⟩
        · push Not at h2; exact ⟨(0, 1), hpC, by simp [h1], by simp [h2]⟩
        · push Not at h1; exact ⟨(1, 0), hpC, by simp [h1], by simp [h2]⟩
        · push Not at h1 h2; exact ⟨(1, 1), hpC, by simp [h1], by simp [h2]⟩
    rw [← hunion, Finset.sum_biUnion (fun i _ j _ hij => hdisj hij)]
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sum_le (Finset.univ : Finset (Fin 2 × Fin 2)) fun idx => ∑ p ∈ B idx, f p) 2
    have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 2 × Fin 2)))
      (f := fun idx => ‖∑ p ∈ B idx, f p‖)
    have hcard : ((Finset.univ : Finset (Fin 2 × Fin 2)).card : ℝ) = 4 := by norm_num
    rw [hcard] at h2
    exact h1.trans h2

/-! ### 3. Exact `(g₁, g₂)` gcd-fibering & `finset_fiber_bucket` packaging -/

/-- Exact arithmetic bounds on `U₀`, `R₀`, `S₀_base`, `u₂ v₂`, `u₁ v₁`, `g₁ u₁ u₂`, `g₂ v₁ v₂`
for a `(3/2)`-ratio sub-block `S_blk` with `A₁ ∈ [L₁, (3/2) L₁]` and `A₂ ∈ [L₂, (3/2) L₂]`! -/
theorem case2_box_geom_bounds {L₁ L₂ A₁ A₂ : ℝ} {g₁ g₂ u₁ u₂ v₁ v₂ : ℕ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hA₁_lo : L₁ ≤ A₁) (hA₁_hi : A₁ ≤ (3 / 2 : ℝ) * L₁)
    (hA₂_lo : L₂ ≤ A₂) (hA₂_hi : A₂ ≤ (3 / 2 : ℝ) * L₂)
    (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂) (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂) (hv₁ : 1 ≤ v₁) (hv₂ : 1 ≤ v₂)
    (hr₁_lo : A₁ ≤ ((g₁ * u₁ : ℕ) : ℝ)) (hr₁_hi : ((g₁ * u₁ : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * A₁)
    (hr₂_lo : A₁ ≤ ((g₁ * u₂ : ℕ) : ℝ)) (hr₂_hi : ((g₁ * u₂ : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * A₁)
    (hs₁_lo : A₂ ≤ ((g₂ * v₁ : ℕ) : ℝ)) (hs₁_hi : ((g₂ * v₁ : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * A₂)
    (hs₂_lo : A₂ ≤ ((g₂ * v₂ : ℕ) : ℝ)) (hs₂_hi : ((g₂ * v₂ : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * A₂) :
    let U₀ : ℕ := max 1 ⌊(A₁ * A₂) / ((g₁ : ℝ) * (g₂ : ℝ))⌋₊
    let R₀ : ℝ := max (g₁ : ℝ) (A₁ ^ 2 / (g₁ : ℝ))
    let S₀_base : ℝ := max (g₂ : ℝ) (A₂ ^ 2 / (g₂ : ℝ))
    1 ≤ U₀ ∧ U₀ ≤ u₂ * v₂ ∧ u₂ * v₂ ≤ 4 * U₀ ∧ U₀ ≤ u₁ * v₁ ∧ u₁ * v₁ ≤ 4 * U₀ ∧
    (L₁ * L₂) / (16 * (g₁ : ℝ) * (g₂ : ℝ)) ≤ (U₀ : ℝ) ∧ (U₀ : ℝ) ≤ 16 * (L₁ * L₂) / ((g₁ : ℝ) * (g₂ : ℝ)) ∧
    1 ≤ R₀ ∧ R₀ ≤ ((g₁ * u₁ * u₂ : ℕ) : ℝ) ∧ ((g₁ * u₁ * u₂ : ℕ) : ℝ) ≤ 16 * R₀ ∧
    L₁ ^ 2 / (16 * (g₁ : ℝ)) ≤ R₀ ∧ R₀ ≤ 16 * L₁ ^ 2 / (g₁ : ℝ) ∧
    1 ≤ S₀_base ∧ S₀_base ≤ ((g₂ * v₁ * v₂ : ℕ) : ℝ) ∧ ((g₂ * v₁ * v₂ : ℕ) : ℝ) ≤ 16 * S₀_base ∧
    L₂ ^ 2 / (16 * (g₂ : ℝ)) ≤ S₀_base ∧ S₀_base ≤ 16 * L₂ ^ 2 / (g₂ : ℝ) := by
  intro U₀ R₀ S₀_base
  have hg₁_pos : (0 : ℝ) < (g₁ : ℝ) := by positivity
  have hg₂_pos : (0 : ℝ) < (g₂ : ℝ) := by positivity
  have hA₁_pos : 0 < A₁ := lt_of_lt_of_le hL₁ hA₁_lo
  have hA₂_pos : 0 < A₂ := lt_of_lt_of_le hL₂ hA₂_lo
  push_cast at hr₁_lo hr₁_hi hr₂_lo hr₂_hi hs₁_lo hs₁_hi hs₂_lo hs₂_hi
  have hu₁_lo : A₁ / (g₁ : ℝ) ≤ (u₁ : ℝ) := (div_le_iff₀' hg₁_pos).mpr hr₁_lo
  have hu₁_hi : (u₁ : ℝ) ≤ (3 / 2 : ℝ) * A₁ / (g₁ : ℝ) := (le_div_iff₀' hg₁_pos).mpr hr₁_hi
  have hu₂_lo : A₁ / (g₁ : ℝ) ≤ (u₂ : ℝ) := (div_le_iff₀' hg₁_pos).mpr hr₂_lo
  have hu₂_hi : (u₂ : ℝ) ≤ (3 / 2 : ℝ) * A₁ / (g₁ : ℝ) := (le_div_iff₀' hg₁_pos).mpr hr₂_hi
  have hv₁_lo : A₂ / (g₂ : ℝ) ≤ (v₁ : ℝ) := (div_le_iff₀' hg₂_pos).mpr hs₁_lo
  have hv₁_hi : (v₁ : ℝ) ≤ (3 / 2 : ℝ) * A₂ / (g₂ : ℝ) := (le_div_iff₀' hg₂_pos).mpr hs₁_hi
  have hv₂_lo : A₂ / (g₂ : ℝ) ≤ (v₂ : ℝ) := (div_le_iff₀' hg₂_pos).mpr hs₂_lo
  have hv₂_hi : (v₂ : ℝ) ≤ (3 / 2 : ℝ) * A₂ / (g₂ : ℝ) := (le_div_iff₀' hg₂_pos).mpr hs₂_hi
  have hg₁_le : (g₁ : ℝ) ≤ (3 / 2 : ℝ) * A₁ := by
    have h0 : (1 : ℝ) ≤ (u₁ : ℝ) := by exact_mod_cast hu₁
    nlinarith only [hr₁_hi, h0, hg₁_pos]
  have hg₂_le : (g₂ : ℝ) ≤ (3 / 2 : ℝ) * A₂ := by
    have h0 : (1 : ℝ) ≤ (v₁ : ℝ) := by exact_mod_cast hv₁
    nlinarith only [hs₁_hi, h0, hg₂_pos]
  set X_uv : ℝ := (A₁ * A₂) / ((g₁ : ℝ) * (g₂ : ℝ))
  have hXuv_lo : (4 / 9 : ℝ) ≤ X_uv := by
    unfold X_uv; rw [le_div_iff₀ (by positivity)]
    nlinarith only [hg₁_le, hg₂_le, hg₁_pos, hg₂_pos, hA₁_pos, hA₂_pos]
  have hp1_lo : X_uv ≤ ((u₂ * v₂ : ℕ) : ℝ) := by
    push_cast; unfold X_uv; rw [show (A₁ * A₂) / ((g₁ : ℝ) * (g₂ : ℝ)) = (A₁ / (g₁ : ℝ)) * (A₂ / (g₂ : ℝ)) by ring]
    exact mul_le_mul hu₂_lo hv₂_lo (by positivity) (by positivity)
  have hp1_hi : ((u₂ * v₂ : ℕ) : ℝ) ≤ (9 / 4 : ℝ) * X_uv := by
    push_cast; unfold X_uv
    calc (u₂ : ℝ) * (v₂ : ℝ) ≤ ((3 / 2 : ℝ) * A₁ / (g₁ : ℝ)) * ((3 / 2 : ℝ) * A₂ / (g₂ : ℝ)) :=
          mul_le_mul hu₂_hi hv₂_hi (Nat.cast_nonneg _) (by positivity)
      _ = (9 / 4 : ℝ) * ((A₁ * A₂) / ((g₁ : ℝ) * (g₂ : ℝ))) := by ring
  have hp2_lo : X_uv ≤ ((u₁ * v₁ : ℕ) : ℝ) := by
    push_cast; unfold X_uv; rw [show (A₁ * A₂) / ((g₁ : ℝ) * (g₂ : ℝ)) = (A₁ / (g₁ : ℝ)) * (A₂ / (g₂ : ℝ)) by ring]
    exact mul_le_mul hu₁_lo hv₁_lo (by positivity) (by positivity)
  have hp2_hi : ((u₁ * v₁ : ℕ) : ℝ) ≤ (9 / 4 : ℝ) * X_uv := by
    push_cast; unfold X_uv
    calc (u₁ : ℝ) * (v₁ : ℝ) ≤ ((3 / 2 : ℝ) * A₁ / (g₁ : ℝ)) * ((3 / 2 : ℝ) * A₂ / (g₂ : ℝ)) :=
          mul_le_mul hu₁_hi hv₁_hi (Nat.cast_nonneg _) (by positivity)
      _ = (9 / 4 : ℝ) * ((A₁ * A₂) / ((g₁ : ℝ) * (g₂ : ℝ))) := by ring
  have hU_le_prod (n : ℕ) (hn1 : 1 ≤ n) (hn_lo : X_uv ≤ (n : ℝ)) : U₀ ≤ n := by
    dsimp only [U₀]; exact max_le hn1 (Nat.floor_le_of_le hn_lo)
  have hprod_le_4U (n : ℕ) (hn_hi : (n : ℝ) ≤ (9 / 4 : ℝ) * X_uv) : n ≤ 4 * U₀ := by
    by_cases hX2 : X_uv < 2
    · have h1 : (n : ℝ) < (9 / 2 : ℝ) := by linarith only [hn_hi, hX2]
      have h2 : n ≤ 4 := by
        by_contra hgt; push Not at hgt
        have h5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
        linarith only [h1, h5]
      have hU1 : 1 ≤ U₀ := le_max_left _ _
      omega
    · push Not at hX2
      have hfl2 : 2 ≤ ⌊X_uv⌋₊ := Nat.le_floor (by norm_cast)
      have hU_ge : (⌊X_uv⌋₊ : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast le_max_right 1 ⌊X_uv⌋₊
      have hX_lt : X_uv < (⌊X_uv⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X_uv
      have hfl2R : (2 : ℝ) ≤ (⌊X_uv⌋₊ : ℝ) := by exact_mod_cast hfl2
      have h4 : (n : ℝ) ≤ 4 * (U₀ : ℝ) := by linarith only [hn_hi, hX_lt, hfl2R, hU_ge]
      exact_mod_cast h4
  have hU_X_lo : (1 / 2 : ℝ) * X_uv ≤ (U₀ : ℝ) := by
    by_cases hX1 : X_uv < 2
    · have h1 : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast le_max_left 1 ⌊X_uv⌋₊
      linarith only [hX1, h1]
    · push Not at hX1
      have hfl_ge : X_uv - 1 < (⌊X_uv⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one X_uv]
      have hU_ge : (⌊X_uv⌋₊ : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast le_max_right 1 ⌊X_uv⌋₊
      linarith only [hX1, hfl_ge, hU_ge]
  have hU_X_hi : (U₀ : ℝ) ≤ (9 / 4 : ℝ) * X_uv := by
    dsimp only [U₀]; push_cast
    exact max_le (by linarith only [hXuv_lo]) ((Nat.floor_le (by positivity)).trans (by linarith only [hXuv_lo]))
  have hXuv_L_lo : (L₁ * L₂) / ((g₁ : ℝ) * (g₂ : ℝ)) ≤ X_uv :=
    div_le_div_of_nonneg_right (mul_le_mul hA₁_lo hA₂_lo hL₂.le hA₁_pos.le) (by positivity)
  have hXuv_L_hi : X_uv ≤ (9 / 4 : ℝ) * ((L₁ * L₂) / ((g₁ : ℝ) * (g₂ : ℝ))) := by
    unfold X_uv
    calc (A₁ * A₂) / ((g₁ : ℝ) * (g₂ : ℝ))
        ≤ (((3 / 2 : ℝ) * L₁) * ((3 / 2 : ℝ) * L₂)) / ((g₁ : ℝ) * (g₂ : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul hA₁_hi hA₂_hi hA₂_pos.le (by positivity)) (by positivity)
      _ = (9 / 4 : ℝ) * ((L₁ * L₂) / ((g₁ : ℝ) * (g₂ : ℝ))) := by ring
  -- `R₀` and `S₀_base` bounds
  have hR_g1 : (g₁ : ℝ) ≤ ((g₁ * u₁ * u₂ : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right g₁ (Nat.mul_pos hu₁ hu₂) |>.trans_eq (by ring)
  have hR_A1 : A₁ ^ 2 / (g₁ : ℝ) ≤ ((g₁ * u₁ * u₂ : ℕ) : ℝ) := by
    push_cast; rw [div_le_iff₀ hg₁_pos]
    calc A₁ ^ 2 = A₁ * A₁ := sq A₁
      _ ≤ ((g₁ : ℝ) * (u₁ : ℝ)) * ((g₁ : ℝ) * (u₂ : ℝ)) := mul_le_mul hr₁_lo hr₂_lo hA₁_pos.le (by positivity)
      _ = (g₁ : ℝ) * (u₁ : ℝ) * (u₂ : ℝ) * (g₁ : ℝ) := by ring
  have hR_hi : ((g₁ * u₁ * u₂ : ℕ) : ℝ) ≤ 16 * R₀ := by
    push_cast
    have h1 : (g₁ : ℝ) * (u₁ : ℝ) * (u₂ : ℝ) ≤ (9 / 4 : ℝ) * (A₁ ^ 2 / (g₁ : ℝ)) := by
      calc (g₁ : ℝ) * (u₁ : ℝ) * (u₂ : ℝ) = ((g₁ : ℝ) * (u₁ : ℝ)) * ((g₁ : ℝ) * (u₂ : ℝ)) / (g₁ : ℝ) := by
            field_simp [hg₁_pos.ne']
        _ ≤ (((3 / 2 : ℝ) * A₁) * ((3 / 2 : ℝ) * A₁)) / (g₁ : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul hr₁_hi hr₂_hi (by positivity) (by positivity)) hg₁_pos.le
        _ = (9 / 4 : ℝ) * (A₁ ^ 2 / (g₁ : ℝ)) := by ring
    have h2 : A₁ ^ 2 / (g₁ : ℝ) ≤ R₀ := le_max_right _ _
    linarith only [h1, h2, show (0 : ℝ) ≤ A₁ ^ 2 / (g₁ : ℝ) by positivity]
  have hR_L_lo : L₁ ^ 2 / (16 * (g₁ : ℝ)) ≤ R₀ := by
    have h1 : L₁ ^ 2 / (16 * (g₁ : ℝ)) ≤ A₁ ^ 2 / (g₁ : ℝ) := by
      have : L₁ ^ 2 ≤ A₁ ^ 2 := pow_le_pow_left₀ hL₁.le hA₁_lo 2
      rw [div_le_div_iff₀ (by positivity) hg₁_pos]; nlinarith only [this, hg₁_pos, sq_nonneg A₁]
    exact h1.trans (le_max_right _ _)
  have hR_L_hi : R₀ ≤ 16 * L₁ ^ 2 / (g₁ : ℝ) := by
    dsimp only [R₀]; refine max_le ?_ ?_
    · rw [le_div_iff₀ hg₁_pos]
      have h1 : (g₁ : ℝ) ≤ (9 / 4 : ℝ) * L₁ := by linarith only [hg₁_le, hA₁_hi]
      have h2 := pow_le_pow_left₀ hg₁_pos.le h1 2
      nlinarith only [h2, sq_nonneg L₁]
    · have h1 : A₁ ^ 2 ≤ ((3 / 2 : ℝ) * L₁) ^ 2 := pow_le_pow_left₀ hA₁_pos.le hA₁_hi 2
      exact div_le_div_of_nonneg_right (by linarith only [h1, sq_nonneg L₁]) hg₁_pos.le
  have hS_g2 : (g₂ : ℝ) ≤ ((g₂ * v₁ * v₂ : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right g₂ (Nat.mul_pos hv₁ hv₂) |>.trans_eq (by ring)
  have hS_A2 : A₂ ^ 2 / (g₂ : ℝ) ≤ ((g₂ * v₁ * v₂ : ℕ) : ℝ) := by
    push_cast; rw [div_le_iff₀ hg₂_pos]
    calc A₂ ^ 2 = A₂ * A₂ := sq A₂
      _ ≤ ((g₂ : ℝ) * (v₁ : ℝ)) * ((g₂ : ℝ) * (v₂ : ℝ)) := mul_le_mul hs₁_lo hs₂_lo hA₂_pos.le (by positivity)
      _ = (g₂ : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) * (g₂ : ℝ) := by ring
  have hS_hi : ((g₂ * v₁ * v₂ : ℕ) : ℝ) ≤ 16 * S₀_base := by
    push_cast
    have h1 : (g₂ : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) ≤ (9 / 4 : ℝ) * (A₂ ^ 2 / (g₂ : ℝ)) := by
      calc (g₂ : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) = ((g₂ : ℝ) * (v₁ : ℝ)) * ((g₂ : ℝ) * (v₂ : ℝ)) / (g₂ : ℝ) := by
            field_simp [hg₂_pos.ne']
        _ ≤ (((3 / 2 : ℝ) * A₂) * ((3 / 2 : ℝ) * A₂)) / (g₂ : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul hs₁_hi hs₂_hi (by positivity) (by positivity)) hg₂_pos.le
        _ = (9 / 4 : ℝ) * (A₂ ^ 2 / (g₂ : ℝ)) := by ring
    have h2 : A₂ ^ 2 / (g₂ : ℝ) ≤ S₀_base := le_max_right _ _
    linarith only [h1, h2, show (0 : ℝ) ≤ A₂ ^ 2 / (g₂ : ℝ) by positivity]
  have hS_L_lo : L₂ ^ 2 / (16 * (g₂ : ℝ)) ≤ S₀_base := by
    have h1 : L₂ ^ 2 / (16 * (g₂ : ℝ)) ≤ A₂ ^ 2 / (g₂ : ℝ) := by
      have : L₂ ^ 2 ≤ A₂ ^ 2 := pow_le_pow_left₀ hL₂.le hA₂_lo 2
      rw [div_le_div_iff₀ (by positivity) hg₂_pos]; nlinarith only [this, hg₂_pos, sq_nonneg A₂]
    exact h1.trans (le_max_right _ _)
  have hS_L_hi : S₀_base ≤ 16 * L₂ ^ 2 / (g₂ : ℝ) := by
    dsimp only [S₀_base]; refine max_le ?_ ?_
    · rw [le_div_iff₀ hg₂_pos]
      have h1 : (g₂ : ℝ) ≤ (9 / 4 : ℝ) * L₂ := by linarith only [hg₂_le, hA₂_hi]
      have h2 := pow_le_pow_left₀ hg₂_pos.le h1 2
      nlinarith only [h2, sq_nonneg L₂]
    · have h1 : A₂ ^ 2 ≤ ((3 / 2 : ℝ) * L₂) ^ 2 := pow_le_pow_left₀ hA₂_pos.le hA₂_hi 2
      exact div_le_div_of_nonneg_right (by linarith only [h1, sq_nonneg L₂]) hg₂_pos.le
  refine ⟨le_max_left _ _, hU_le_prod (u₂ * v₂) (Nat.mul_pos hu₂ hv₂) hp1_lo, hprod_le_4U _ hp1_hi,
    hU_le_prod (u₁ * v₁) (Nat.mul_pos hu₁ hv₁) hp2_lo, hprod_le_4U _ hp2_hi, ?_, ?_,
    (by exact_mod_cast hg₁ : (1 : ℝ) ≤ (g₁ : ℝ)).trans (le_max_left _ _),
    max_le hR_g1 hR_A1, hR_hi, hR_L_lo, hR_L_hi,
    (by exact_mod_cast hg₂ : (1 : ℝ) ≤ (g₂ : ℝ)).trans (le_max_left _ _),
    max_le hS_g2 hS_A2, hS_hi, hS_L_lo, hS_L_hi⟩
  · calc (L₁ * L₂) / (16 * (g₁ : ℝ) * (g₂ : ℝ))
        = (1 / 16 : ℝ) * ((L₁ * L₂) / ((g₁ : ℝ) * (g₂ : ℝ))) := by ring
      _ ≤ (1 / 2 : ℝ) * X_uv := by linarith only [hXuv_L_lo, show (0 : ℝ) ≤ (L₁ * L₂) / ((g₁ : ℝ) * (g₂ : ℝ)) by positivity]
      _ ≤ (U₀ : ℝ) := hU_X_lo
  · calc (U₀ : ℝ) ≤ (9 / 4 : ℝ) * X_uv := hU_X_hi
      _ ≤ (9 / 4 : ℝ) * ((9 / 4 : ℝ) * ((L₁ * L₂) / ((g₁ : ℝ) * (g₂ : ℝ)))) :=
          mul_le_mul_of_nonneg_left hXuv_L_hi (by norm_num)
      _ ≤ 16 * (L₁ * L₂) / ((g₁ : ℝ) * (g₂ : ℝ)) := by
          have h0 : 0 ≤ (L₁ * L₂) / ((g₁ : ℝ) * (g₂ : ℝ)) := by positivity
          linarith only [h0, show 16 * (L₁ * L₂) / ((g₁ : ℝ) * (g₂ : ℝ)) = 16 * ((L₁ * L₂) / ((g₁ : ℝ) * (g₂ : ℝ))) by ring]

/-- Fiber cardinality bound for `π : ((u₁, u₂), (v₁, v₂)) ↦ (u₂ * v₂, u₁ * v₁)` on positive 4-tuples:
every fiber at `(p₁, p₂)` has cardinality `≤ p₁.divisors.card * p₂.divisors.card`! -/
theorem case2_prod_fiber_card_le (Q : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hQ : ∀ q ∈ Q, 1 ≤ q.1.1 ∧ 1 ≤ q.1.2 ∧ 1 ≤ q.2.1 ∧ 1 ≤ q.2.2) (b : ℕ × ℕ) :
    (Q.filter (fun q => (q.1.2 * q.2.2, q.1.1 * q.2.1) = b)).card ≤
      b.1.divisors.card * b.2.divisors.card := by
  set F := Q.filter (fun q => (q.1.2 * q.2.2, q.1.1 * q.2.1) = b)
  by_cases hne : F.Nonempty
  · obtain ⟨q₀, hq₀⟩ := hne
    have hq₀Q := (Finset.mem_filter.mp hq₀).1
    have hq₀b := (Finset.mem_filter.mp hq₀).2
    have hb1_pos : 0 < b.1 := by
      have := (Prod.ext_iff.mp hq₀b).1; dsimp only at this
      rw [← this]; exact Nat.mul_pos (hQ q₀ hq₀Q).2.1 (hQ q₀ hq₀Q).2.2.2
    have hb2_pos : 0 < b.2 := by
      have := (Prod.ext_iff.mp hq₀b).2; dsimp only at this
      rw [← this]; exact Nat.mul_pos (hQ q₀ hq₀Q).1 (hQ q₀ hq₀Q).2.2.1
    have hinj : Set.InjOn (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.2, q.1.1)) (F : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
      intro x hx y hy hxy
      obtain ⟨hxQ, hxb⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyQ, hyb⟩ := Finset.mem_filter.mp hy
      obtain ⟨h12, h11⟩ := Prod.ext_iff.mp hxy; dsimp only at h12 h11
      have hxb1 : x.1.2 * x.2.2 = b.1 := (Prod.ext_iff.mp hxb).1
      have hxb2 : x.1.1 * x.2.1 = b.2 := (Prod.ext_iff.mp hxb).2
      have hyb1 : y.1.2 * y.2.2 = b.1 := (Prod.ext_iff.mp hyb).1
      have hyb2 : y.1.1 * y.2.1 = b.2 := (Prod.ext_iff.mp hyb).2
      have h22 : x.2.2 = y.2.2 := Nat.eq_of_mul_eq_mul_left (hQ x hxQ).2.1 (by rw [hxb1, ← hyb1, h12])
      have h21 : x.2.1 = y.2.1 := Nat.eq_of_mul_eq_mul_left (hQ x hxQ).1 (by rw [hxb2, ← hyb2, h11])
      exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
    have himg : F.image (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.2, q.1.1)) ⊆ b.1.divisors ×ˢ b.2.divisors := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hqb := (Finset.mem_filter.mp hq).2
      have h1 : q.1.2 * q.2.2 = b.1 := (Prod.ext_iff.mp hqb).1
      have h2 : q.1.1 * q.2.1 = b.2 := (Prod.ext_iff.mp hqb).2
      exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨q.2.2, h1.symm⟩, hb1_pos.ne'⟩,
        Nat.mem_divisors.mpr ⟨⟨q.2.1, h2.symm⟩, hb2_pos.ne'⟩⟩
    calc F.card = (F.image (fun q => (q.1.2, q.1.1))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (b.1.divisors ×ˢ b.2.divisors).card := Finset.card_le_card himg
      _ = b.1.divisors.card * b.2.divisors.card := Finset.card_product _ _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-! ### 4. Shifted smooth-dyadic Poisson decomposition (Case 2B) -/

/-- Uniform shifted smooth-dyadic Poisson decomposition + rapid-decay tail bound for
`s1_shifted_b_poisson_kloosterman`: decomposes
`∑' j : ℤ, 𝓕 dispPhiS (j K₀ / (f₁ M)) * s1InvPhaseBfi f₁ M (j * k₁) * S(j, N'; M)`
into `j = 0`, the smooth dyadic shells `k_j ∈ range (L_J + 1)` for `±j`, and a rapidly decaying tail! -/
theorem s1_shifted_kloosterman_smooth_dyadic_decomp {N_dec : ℕ} (hN : 2 ≤ N_dec) :
    ∃ C_tail : ℝ, 0 < C_tail ∧
      ∀ {K₀ f₁ M L_J : ℕ} [NeZero M], 1 ≤ K₀ → 1 ≤ f₁ → 1 ≤ M → ∀ (k₁ : ℕ) (N' : ZMod M),
        let J_cut : ℕ := 2 ^ L_J
        let F : ℤ → ℂ := fun j =>
          𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) *
            s1InvPhaseBfi f₁ M (j * (k₁ : ℤ)) * kloostermanSum M (j : ZMod M) N'
        ‖(∑' j : ℤ, F j) - F 0 -
          (∑ k_j ∈ Finset.range (L_J + 1), ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
            dyadPart k_j (j : ℝ) * (F (j : ℤ) + F (-(j : ℤ))))‖ ≤
          C_tail * (M : ℝ) * (((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_cut : ℝ))⁻¹ ^ (N_dec - 1) *
            (((f₁ * M : ℕ) : ℝ) / (K₀ : ℝ) + (J_cut : ℝ)) := by
  obtain ⟨C_tr, hCtr_pos, hTr⟩ := s1_shifted_b_poisson_tail_bound_unif hN
  obtain ⟨C_dec, hCdec_pos, hDec⟩ := schwartz_fourier_decay dispPhiS N_dec
  refine ⟨C_tr + 2 * C_dec, by positivity, ?_⟩
  intro K₀ f₁ M L_J _ hK₀ hf₁ hM k₁ N' J_cut F
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hfM_pos : (0 : ℝ) < ((f₁ * M : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hf₁ hM
  have hJ1 : 1 ≤ J_cut := Nat.one_le_pow L_J 2 (by decide)
  have hJ_pos : (0 : ℝ) < (J_cut : ℝ) := by positivity
  have hdyad_eq :
      (∑ k_j ∈ Finset.range (L_J + 1), ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
        dyadPart k_j (j : ℝ) * (F (j : ℤ) + F (-(j : ℤ)))) =
      (∑ j ∈ Finset.Icc 1 J_cut, (F (j : ℤ) + F (-(j : ℤ)))) +
      (∑ j ∈ Finset.Icc (J_cut + 1) (2 * J_cut),
        (∑ k_j ∈ Finset.range (L_J + 1), dyadPart k_j (j : ℝ)) * (F (j : ℤ) + F (-(j : ℤ)))) := by
    have hpad : ∀ k_j ∈ Finset.range (L_J + 1),
        (∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊, dyadPart k_j (j : ℝ) * (F (j : ℤ) + F (-(j : ℤ)))) =
        ∑ j ∈ Finset.Icc (1 : ℕ) (2 * J_cut), dyadPart k_j (j : ℝ) * (F (j : ℤ) + F (-(j : ℤ))) := by
      intro k_j hkj
      have hk_le : k_j ≤ L_J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkj)
      have hpow_le : (2 : ℝ) ^ k_j ≤ (J_cut : ℝ) := by
        dsimp only [J_cut]; exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk_le
      have hsub : Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊ ⊆ Finset.Icc (1 : ℕ) (2 * J_cut) := fun j hj => by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
        exact Finset.mem_Icc.mpr ⟨h1, h2.trans (Nat.floor_le_of_le (by push_cast; linarith only [hpow_le]))⟩
      refine Finset.sum_subset hsub fun j hj hnot => ?_
      have hj_gt : 2 * (2 : ℝ) ^ k_j < (j : ℝ) := by
        by_contra hle; push Not at hle
        exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, Nat.le_floor hle⟩)
      have h0 : dyadPart k_j (j : ℝ) = 0 :=
        dyadPart_support k_j (j : ℝ) (fun hm => by linarith only [hm.2, hj_gt])
      rw [h0, zero_mul]
    rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    have hsplit : Finset.Icc (1 : ℕ) (2 * J_cut) = Finset.Icc 1 J_cut ∪ Finset.Icc (J_cut + 1) (2 * J_cut) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 J_cut) (Finset.Icc (J_cut + 1) (2 * J_cut)) :=
      Finset.disjoint_left.mpr fun j h1 h2 => by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
    rw [hsplit, Finset.sum_union hdisj]; congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    rw [dyadPart_sum_eq_one (L := L_J) (by exact_mod_cast h1) (by dsimp only [J_cut] at h2; exact_mod_cast h2), one_mul]
  have hsym_sum :
      F 0 + ∑ j ∈ Finset.Icc 1 J_cut, (F (j : ℤ) + F (-(j : ℤ))) =
      ∑ j ∈ Finset.Icc (-(J_cut : ℤ)) (J_cut : ℤ), F j := by
    have hdisj1 : Disjoint (Finset.Icc (-(J_cut : ℤ)) (-1)) ({0} ∪ Finset.Icc (1 : ℤ) (J_cut : ℤ)) :=
      Finset.disjoint_left.mpr fun x hx hy => by
        have := (Finset.mem_Icc.mp hx).2
        rcases Finset.mem_union.mp hy with h0 | hp
        · simp at h0; omega
        · have := (Finset.mem_Icc.mp hp).1; omega
    have hdisj2 : Disjoint ({0} : Finset ℤ) (Finset.Icc (1 : ℤ) (J_cut : ℤ)) :=
      Finset.disjoint_singleton_left.mpr (by simp)
    have hunion : Finset.Icc (-(J_cut : ℤ)) (J_cut : ℤ) =
        Finset.Icc (-(J_cut : ℤ)) (-1) ∪ ({0} ∪ Finset.Icc (1 : ℤ) (J_cut : ℤ)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    have hpos_eq : (∑ j ∈ Finset.Icc (1 : ℤ) (J_cut : ℤ), F j) = ∑ j ∈ Finset.Icc 1 J_cut, F (j : ℤ) := by
      refine Finset.sum_bij (fun (j : ℤ) _ => j.toNat) ?_ ?_ ?_ ?_
      · intro j hj; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb h; have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega
      · intro n hn; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
        exact ⟨(n : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_natCast n⟩
      · intro j hj; have := (Finset.mem_Icc.mp hj).1; congr 1; omega
    have hneg_eq : (∑ j ∈ Finset.Icc (-(J_cut : ℤ)) (-1), F j) = ∑ j ∈ Finset.Icc 1 J_cut, F (-(j : ℤ)) := by
      refine Finset.sum_bij (fun (j : ℤ) _ => (-j).toNat) ?_ ?_ ?_ ?_
      · intro j hj; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb h; have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hb).2; omega
      · intro n hn; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
        exact ⟨-(n : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
      · intro j hj; have := (Finset.mem_Icc.mp hj).2; congr 1; omega
    rw [hunion, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton,
      hpos_eq, hneg_eq, Finset.sum_add_distrib]; ring
  have hrew :
      (∑' j : ℤ, F j) - F 0 -
        (∑ k_j ∈ Finset.range (L_J + 1), ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
          dyadPart k_j (j : ℝ) * (F (j : ℤ) + F (-(j : ℤ)))) =
      ((∑' j : ℤ, F j) - ∑ j ∈ Finset.Icc (-(J_cut : ℤ)) (J_cut : ℤ), F j) -
      (∑ j ∈ Finset.Icc (J_cut + 1) (2 * J_cut),
        (∑ k_j ∈ Finset.range (L_J + 1), dyadPart k_j (j : ℝ)) * (F (j : ℤ) + F (-(j : ℤ)))) := by
    rw [hdyad_eq, ← hsym_sum]; ring
  rw [hrew]
  have htr_bd := hTr hK₀ hf₁ hM hJ1 k₁ N'
  have hkl_le (j : ℤ) : ‖kloostermanSum M (j : ZMod M) N'‖ ≤ (M : ℝ) := by
    unfold kloostermanSum
    calc _ ≤ ∑ _x : (ZMod M)ˣ, (1 : ℝ) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => by
            have hz : ((j : ZMod M) * (x : ZMod M) + N' * (↑x⁻¹ : ZMod M)) =
                ((((j : ZMod M) * (x : ZMod M) + N' * (↑x⁻¹ : ZMod M)).val : ℤ) : ZMod M) := by simp
            rw [hz, stdAddChar_intCast_eq_e M _, crossCuspExp_norm])
      _ = (Nat.totient M : ℝ) := by simp [ZMod.card_units_eq_totient]
      _ ≤ (M : ℝ) := by exact_mod_cast Nat.totient_le M
  have hbd_res :
      ‖∑ j ∈ Finset.Icc (J_cut + 1) (2 * J_cut),
          (∑ k_j ∈ Finset.range (L_J + 1), dyadPart k_j (j : ℝ)) * (F (j : ℤ) + F (-(j : ℤ)))‖ ≤
        (2 * C_dec) * (M : ℝ) * (((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_cut : ℝ))⁻¹ ^ (N_dec - 1) * (J_cut : ℝ) := by
    have hpt : ∀ j ∈ Finset.Icc (J_cut + 1) (2 * J_cut),
        ‖(∑ k_j ∈ Finset.range (L_J + 1), dyadPart k_j (j : ℝ)) * (F (j : ℤ) + F (-(j : ℤ)))‖ ≤
          (2 * C_dec) * (M : ℝ) * (((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_cut : ℝ))⁻¹ ^ (N_dec - 1) := by
      intro j hj
      have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
      have hj_ge : (J_cut : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show J_cut ≤ j by have := (Finset.mem_Icc.mp hj).1; omega)
      rw [norm_mul]
      have h1 : ‖∑ k_j ∈ Finset.range (L_J + 1), dyadPart k_j (j : ℝ)‖ ≤ 1 :=
        norm_dyadPart_sum_le_one (by exact_mod_cast hj1)
      have hFj (s : ℤ) (hs : |s| = 1) : ‖F (s * (j : ℤ))‖ ≤
          C_dec * (M : ℝ) * (((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_cut : ℝ))⁻¹ ^ (N_dec - 1) := by
        dsimp only [F]; rw [norm_mul, norm_mul]
        have hFdec := hDec ((s * (j : ℤ) : ℤ) * (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ))
        have habs_ge : ((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_cut : ℝ) ≤
            |((s * (j : ℤ) : ℤ) : ℝ) * (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)| := by
          have hsR : |(s : ℝ)| = 1 := by exact_mod_cast hs
          push_cast; rw [abs_div, abs_mul, abs_mul, hsR, one_mul, abs_of_nonneg (Nat.cast_nonneg j),
            abs_of_pos hK₀_pos, abs_of_pos (by positivity : (0 : ℝ) < (f₁ : ℝ) * (M : ℝ)),
            mul_div_assoc, mul_comm ((K₀ : ℝ) / ((f₁ : ℝ) * (M : ℝ)))]
          exact mul_le_mul_of_nonneg_right hj_ge (by positivity)
        have h1_le : ((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_cut : ℝ) ≤
            1 + |((s * (j : ℤ) : ℤ) : ℝ) * (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)| := by linarith only [habs_ge]
        have hpow_ge : (((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_cut : ℝ)) ^ (N_dec - 1) ≤
            (1 + |((s * (j : ℤ) : ℤ) : ℝ) * (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)|) ^ N_dec := by
          have hA1 : (1 : ℝ) ≤ 1 + |((s * (j : ℤ) : ℤ) : ℝ) * (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)| := by
            linarith only [abs_nonneg (((s * (j : ℤ) : ℤ) : ℝ) * (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ))]
          calc (((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_cut : ℝ)) ^ (N_dec - 1)
              ≤ (1 + |((s * (j : ℤ) : ℤ) : ℝ) * (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)|) ^ (N_dec - 1) :=
                pow_le_pow_left₀ (by positivity) h1_le (N_dec - 1)
            _ ≤ (1 + |((s * (j : ℤ) : ℤ) : ℝ) * (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)|) ^ N_dec :=
                pow_le_pow_right₀ hA1 (Nat.sub_le N_dec 1)
        have hFbd : ‖𝓕 (dispPhiS : ℝ → ℂ) (((s * (j : ℤ) : ℤ) : ℝ) * (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ))‖ ≤
            C_dec * (((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_cut : ℝ))⁻¹ ^ (N_dec - 1) := by
          calc _ ≤ C_dec / (1 + |((s * (j : ℤ) : ℤ) : ℝ) * (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)|) ^ N_dec := hFdec
            _ ≤ C_dec / (((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_cut : ℝ)) ^ (N_dec - 1) :=
                div_le_div_of_nonneg_left hCdec_pos.le (by positivity) hpow_ge
            _ = C_dec * (((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_cut : ℝ))⁻¹ ^ (N_dec - 1) := by rw [div_eq_mul_inv, inv_pow]
        have hph1 : ‖s1InvPhaseBfi f₁ M (s * (j : ℤ) * (k₁ : ℤ))‖ ≤ 1 := norm_s1InvPhaseBfi_le_one _ _ _
        calc _ ≤ (C_dec * (((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_cut : ℝ))⁻¹ ^ (N_dec - 1)) * 1 * (M : ℝ) :=
              mul_le_mul (mul_le_mul hFbd hph1 (norm_nonneg _) (by positivity)) (hkl_le _) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hsumF : ‖F (j : ℤ) + F (-(j : ℤ))‖ ≤
          (2 * C_dec) * (M : ℝ) * (((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_cut : ℝ))⁻¹ ^ (N_dec - 1) := by
        have hpos := hFj 1 (by norm_num); simp only [one_mul] at hpos
        have hneg := hFj (-1) (by norm_num); simp only [neg_mul, one_mul] at hneg
        exact (norm_add_le _ _).trans (by linarith only [hpos, hneg])
      exact (mul_le_mul h1 hsumF (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    calc _ ≤ ∑ _j ∈ Finset.Icc (J_cut + 1) (2 * J_cut),
            (2 * C_dec) * (M : ℝ) * (((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_cut : ℝ))⁻¹ ^ (N_dec - 1) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
      _ = ((Finset.Icc (J_cut + 1) (2 * J_cut)).card : ℝ) *
            ((2 * C_dec) * (M : ℝ) * (((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_cut : ℝ))⁻¹ ^ (N_dec - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 * C_dec) * (M : ℝ) * (((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_cut : ℝ))⁻¹ ^ (N_dec - 1) * (J_cut : ℝ) := by
          have hc : (Finset.Icc (J_cut + 1) (2 * J_cut)).card = J_cut := by rw [Nat.card_Icc]; omega
          rw [hc]; ring
  calc _ ≤ ‖(∑' j : ℤ, F j) - ∑ j ∈ Finset.Icc (-(J_cut : ℤ)) (J_cut : ℤ), F j‖ +
          ‖∑ j ∈ Finset.Icc (J_cut + 1) (2 * J_cut),
            (∑ k_j ∈ Finset.range (L_J + 1), dyadPart k_j (j : ℝ)) * (F (j : ℤ) + F (-(j : ℤ)))‖ := norm_sub_le _ _
    _ ≤ C_tr * (M : ℝ) * (((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_cut : ℝ))⁻¹ ^ (N_dec - 1) * (((f₁ * M : ℕ) : ℝ) / (K₀ : ℝ)) +
        (2 * C_dec) * (M : ℝ) * (((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_cut : ℝ))⁻¹ ^ (N_dec - 1) * (J_cut : ℝ) := by
        exact add_le_add htr_bd hbd_res
    _ ≤ (C_tr + 2 * C_dec) * (M : ℝ) * (((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_cut : ℝ))⁻¹ ^ (N_dec - 1) *
          (((f₁ * M : ℕ) : ℝ) / (K₀ : ℝ) + (J_cut : ℝ)) := by
        set A_f : ℝ := (M : ℝ) * (((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_cut : ℝ))⁻¹ ^ (N_dec - 1)
        set B_f : ℝ := ((f₁ * M : ℕ) : ℝ) / (K₀ : ℝ)
        have hA_nn : 0 ≤ A_f := by dsimp only [A_f]; positivity
        have hB_nn : 0 ≤ B_f := by dsimp only [B_f]; positivity
        have hdiff : (C_tr + 2 * C_dec) * A_f * (B_f + (J_cut : ℝ)) -
            (C_tr * A_f * B_f + (2 * C_dec) * A_f * (J_cut : ℝ)) =
            2 * C_dec * A_f * B_f + C_tr * A_f * (J_cut : ℝ) := by ring
        have hnn : 0 ≤ 2 * C_dec * A_f * B_f + C_tr * A_f * (J_cut : ℝ) := by positivity
        have h1 : C_tr * (M : ℝ) * (((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_cut : ℝ))⁻¹ ^ (N_dec - 1) * B_f = C_tr * A_f * B_f := by
          dsimp only [A_f]; ring
        have h2 : (2 * C_dec) * (M : ℝ) * (((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_cut : ℝ))⁻¹ ^ (N_dec - 1) * (J_cut : ℝ) = (2 * C_dec) * A_f * (J_cut : ℝ) := by
          dsimp only [A_f]; ring
        have h3 : (C_tr + 2 * C_dec) * (M : ℝ) * (((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_cut : ℝ))⁻¹ ^ (N_dec - 1) * (B_f + (J_cut : ℝ)) =
            (C_tr + 2 * C_dec) * A_f * (B_f + (J_cut : ℝ)) := by dsimp only [A_f]; ring
        linarith only [hdiff, hnn, h1, h2, h3]

/-! ### 5. Tight `(9/4)` `s_base` bound, `(j, c, s)` Mellin separation, and Case 2A Möbius split -/

/-- Tight `(9/4)` upper bound on `s_base = g₂ * v₁ * v₂` for a `(3/2)`-ratio sub-block:
always lies in `[S₀_base, (9/4) * S₀_base]`, so splitting at `(3/2) * S₀_base` gives TWO pieces
each with ratio `≤ 3/2` (fitting `r' ∈ [1, 30] ⊆ [1, 32]` in `mellinSepInvS32`!). -/
theorem case2_box_s_base_tight {A₂ : ℝ} {g₂ v₁ v₂ : ℕ}
    (hA₂ : 0 < A₂) (hg₂ : 1 ≤ g₂) (hv₁ : 1 ≤ v₁) (hv₂ : 1 ≤ v₂)
    (hs₁_lo : A₂ ≤ ((g₂ * v₁ : ℕ) : ℝ)) (hs₁_hi : ((g₂ * v₁ : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * A₂)
    (hs₂_lo : A₂ ≤ ((g₂ * v₂ : ℕ) : ℝ)) (hs₂_hi : ((g₂ * v₂ : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * A₂) :
    let S₀_base : ℝ := max (g₂ : ℝ) (A₂ ^ 2 / (g₂ : ℝ))
    S₀_base ≤ ((g₂ * v₁ * v₂ : ℕ) : ℝ) ∧ ((g₂ * v₁ * v₂ : ℕ) : ℝ) ≤ (9 / 4 : ℝ) * S₀_base := by
  intro S₀_base
  have hg₂_pos : (0 : ℝ) < (g₂ : ℝ) := by positivity
  push_cast at hs₁_lo hs₁_hi hs₂_lo hs₂_hi
  have hS_g2 : (g₂ : ℝ) ≤ ((g₂ * v₁ * v₂ : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right g₂ (Nat.mul_pos hv₁ hv₂) |>.trans_eq (by ring)
  have hS_A2 : A₂ ^ 2 / (g₂ : ℝ) ≤ ((g₂ * v₁ * v₂ : ℕ) : ℝ) := by
    push_cast; rw [div_le_iff₀ hg₂_pos]
    calc A₂ ^ 2 = A₂ * A₂ := sq A₂
      _ ≤ ((g₂ : ℝ) * (v₁ : ℝ)) * ((g₂ : ℝ) * (v₂ : ℝ)) := mul_le_mul hs₁_lo hs₂_lo hA₂.le (by positivity)
      _ = (g₂ : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) * (g₂ : ℝ) := by ring
  refine ⟨max_le hS_g2 hS_A2, ?_⟩
  push_cast
  have h1 : (g₂ : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) ≤ (9 / 4 : ℝ) * (A₂ ^ 2 / (g₂ : ℝ)) := by
    calc (g₂ : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) = ((g₂ : ℝ) * (v₁ : ℝ)) * ((g₂ : ℝ) * (v₂ : ℝ)) / (g₂ : ℝ) := by
          field_simp [hg₂_pos.ne']
      _ ≤ (((3 / 2 : ℝ) * A₂) * ((3 / 2 : ℝ) * A₂)) / (g₂ : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul hs₁_hi hs₂_hi (by positivity) (by positivity)) hg₂_pos.le
      _ = (9 / 4 : ℝ) * (A₂ ^ 2 / (g₂ : ℝ)) := by ring
  have h2 : A₂ ^ 2 / (g₂ : ℝ) ≤ S₀_base := le_max_right _ _
  linarith only [h1, h2]

/-- Exact `(j, c, s)` Mellin separation via `mellinSepInvS32` when `s ∈ [S_ref, (3/2) * S_ref]`:
`r' = 4 * (c / C_s) * (M_j / j) * (s / S_ref) ∈ [1, 30] ⊆ [1, 32]`, separating `𝓕 dispPhiS (ε_j j A_scale / (c * s))`
into `c`-factor, `j`-factor, and unit-modulus `(p, ξ)`-twist `crossCuspExp (ξ * log (s / S_ref))`! -/
theorem mellinSep_j_c_s_identity {A_scale C_s S_ref : ℝ} {k_j j c s : ℕ} {ε_j : ℝ}
    (hCs : 0 < C_s) (hSref : 0 < S_ref) (hj : 1 ≤ j) (hc : 1 ≤ c)
    (hs_lo : S_ref ≤ (s : ℝ)) (hs_hi : (s : ℝ) ≤ (3 / 2 : ℝ) * S_ref) :
    let M_j : ℝ := (2 : ℝ) ^ k_j
    let y_j : ℝ := ε_j * (4 * M_j * A_scale / (C_s * S_ref))
    (((C_s / (c : ℝ)) * (S_ref / (s : ℝ)) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s) *
      𝓕 (dispPhiS : ℝ → ℂ) (ε_j * (j : ℝ) * A_scale / ((c * s : ℕ) : ℝ)) * dyadPart k_j (j : ℝ) =
      (4 : ℂ) * ∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
        crossCuspExp (ξ * Real.log ((s : ℝ) / S_ref)) *
        (dispPhiS ((c : ℝ) / C_s) * crossCuspExp (ξ * Real.log ((c : ℝ) / C_s))) *
        (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) := by
  intro M_j y_j
  have hMj : 0 < M_j := by unfold M_j; positivity
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hs_pos : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le hSref hs_lo
  by_cases hc_mem : (c : ℝ) / C_s ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
  · by_cases hj_mem : (j : ℝ) ∈ Set.Icc (M_j / 2) (2 * M_j)
    · set r' : ℝ := 4 * ((c : ℝ) / C_s) * (M_j / (j : ℝ)) * ((s : ℝ) / S_ref)
      have hs_rat1 : (1 : ℝ) ≤ (s : ℝ) / S_ref := (one_le_div hSref).mpr hs_lo
      have hs_rat2 : (s : ℝ) / S_ref ≤ (3 / 2 : ℝ) := (div_le_iff₀ hSref).mpr hs_hi
      have h1 : (1 / 2 : ℝ) ≤ M_j / (j : ℝ) := (le_div_iff₀ hj_pos).mpr (by linarith only [hj_mem.2])
      have h2 : M_j / (j : ℝ) ≤ 2 := (div_le_iff₀ hj_pos).mpr (by linarith only [hj_mem.1])
      have hr'_mem : r' ∈ Set.Icc (1 : ℝ) 32 := by
        unfold r'
        have hbase_lo : (1 : ℝ) ≤ 4 * ((c : ℝ) / C_s) * (M_j / (j : ℝ)) := by nlinarith only [h1, hc_mem.1]
        have hbase_hi : 4 * ((c : ℝ) / C_s) * (M_j / (j : ℝ)) ≤ 20 := by
          nlinarith only [h2, hc_mem.2, show (0 : ℝ) ≤ (c : ℝ) / C_s by positivity, show (0 : ℝ) ≤ M_j / (j : ℝ) by positivity]
        constructor <;> nlinarith only [hbase_lo, hbase_hi, hs_rat1, hs_rat2]
      have hm := mellinSepInvS32_eq_fourier_inv y_j hr'_mem
      have hy_div : y_j / r' = ε_j * (j : ℝ) * A_scale / ((c * s : ℕ) : ℝ) := by
        unfold y_j r'; push_cast; field_simp [hCs.ne', hSref.ne', hc_pos.ne', hs_pos.ne', hMj.ne', hj_pos.ne']
      rw [hy_div] at hm
      have hlog_r' : Real.log r' = Real.log 4 + Real.log ((s : ℝ) / S_ref) +
          Real.log ((c : ℝ) / C_s) - Real.log ((j : ℝ) / M_j) := by
        unfold r'
        have hrat1 : 4 * ((c : ℝ) / C_s) * (M_j / (j : ℝ)) * ((s : ℝ) / S_ref) =
            (4 * ((s : ℝ) / S_ref) * ((c : ℝ) / C_s)) / ((j : ℝ) / M_j) := by
          field_simp [hj_pos.ne', hMj.ne', hCs.ne', hSref.ne']
        rw [hrat1, Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity)]
      have hpull :
          (((C_s / (c : ℝ)) * (S_ref / (s : ℝ)) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s) *
            𝓕 (dispPhiS : ℝ → ℂ) (ε_j * (j : ℝ) * A_scale / ((c * s : ℕ) : ℝ)) * dyadPart k_j (j : ℝ) =
          (4 : ℂ) * (dispPhiS ((c : ℝ) / C_s) * dyadPartInv k_j (j : ℝ)) *
            (((1 / r' : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) (ε_j * (j : ℝ) * A_scale / ((c * s : ℕ) : ℝ))) := by
        rw [dyadPartInv_apply hj_pos]
        have hreal : (C_s / (c : ℝ)) * (S_ref / (s : ℝ)) = 4 * (M_j / (j : ℝ)) * (1 / r') := by
          unfold r'; field_simp [hCs.ne', hSref.ne', hc_pos.ne', hs_pos.ne', hMj.ne', hj_pos.ne']
        have hC : (((C_s / (c : ℝ)) * (S_ref / (s : ℝ)) : ℝ) : ℂ) =
            (4 : ℂ) * ((M_j / (j : ℝ) : ℝ) : ℂ) * ((1 / r' : ℝ) : ℂ) := by exact_mod_cast hreal
        rw [hC]; unfold M_j; ring
      rw [hpull, hm, mul_assoc, ← MeasureTheory.integral_const_mul (dispPhiS ((c : ℝ) / C_s) * dyadPartInv k_j (j : ℝ))]
      refine congrArg ((4 : ℂ) * ·) (integral_congr_ae (Eventually.of_forall fun ξ => ?_))
      dsimp only
      have hexp : crossCuspExp (ξ * Real.log r') =
          crossCuspExp (ξ * Real.log 4) * crossCuspExp (ξ * Real.log ((s : ℝ) / S_ref)) *
          crossCuspExp (ξ * Real.log ((c : ℝ) / C_s)) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j)) := by
        rw [← crossCuspExp_add_eq, ← crossCuspExp_add_eq, ← crossCuspExp_add_eq, hlog_r']; congr 1; ring
      rw [hexp]; ring
    · have hd0 : dyadPart k_j (j : ℝ) = 0 := dyadPart_support k_j (j : ℝ) hj_mem
      have hdi0 : dyadPartInv k_j (j : ℝ) = 0 := dyadPartInv_eq_zero_of_not_mem hj_mem
      simp [hd0, hdi0]
  · have hdp0 : dispPhiS ((c : ℝ) / C_s) = 0 := by
      rw [dispPhiS_apply, dispPhi_eq_zero_of_not_mem hc_mem, Complex.ofReal_zero]
    simp [hdp0]

/-- Exact Case 2A Möbius factorization of `1_{f.Coprime (k₁ * s)}` into `(d₁, e_s)` with
`d₁ * e_s ∣ f`, `d₁ ∣ k₁`, `e_s ∣ s`, `d₁.Coprime s`! -/
theorem moebius_coprime_mul_split {f k₁ s : ℕ} (hf : 1 ≤ f) (hs : 1 ≤ s) :
    (if f.Coprime (k₁ * s) then (1 : ℂ) else 0) =
      ∑ d₁ ∈ f.divisors, ∑ e_s ∈ f.divisors,
        if d₁ * e_s ∣ f ∧ d₁ ∣ k₁ ∧ e_s ∣ s ∧ d₁.Coprime s then
          ((ArithmeticFunction.moebius (d₁ * e_s) : ℤ) : ℂ)
        else 0 := by
  rw [moebius_coprime_indicator (a := f) (b := k₁ * s) hf]
  rw [← Finset.sum_product']
  have hmaps : ∀ p ∈ (f.divisors ×ˢ f.divisors).filter (fun p => p.1 * p.2 ∣ f ∧ p.1 ∣ k₁ ∧ p.2 ∣ s ∧ p.1.Coprime s),
      p.1 * p.2 ∈ f.divisors := fun p hp =>
    Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hp).2.1, by omega⟩
  conv_rhs =>
    rw [← Finset.sum_filter]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d_f hdf => ?_
  have hdf_dvd : d_f ∣ f := (Nat.mem_divisors.mp hdf).1
  have hdf_pos : 1 ≤ d_f := Nat.pos_of_dvd_of_pos hdf_dvd hf
  set F := ((f.divisors ×ˢ f.divisors).filter (fun p => p.1 * p.2 ∣ f ∧ p.1 ∣ k₁ ∧ p.2 ∣ s ∧ p.1.Coprime s)).filter
    (fun p => p.1 * p.2 = d_f)
  by_cases hsq : Squarefree d_f
  · by_cases hdvd : d_f ∣ k₁ * s
    · rw [ite_eq_left hdvd]
      let e₀ := Nat.gcd d_f s
      let d₀ := d_f / e₀
      have he₀_dvd_df : e₀ ∣ d_f := Nat.gcd_dvd_left d_f s
      have he₀_dvd_s : e₀ ∣ s := Nat.gcd_dvd_right d_f s
      have he₀_pos : 1 ≤ e₀ := Nat.gcd_pos_of_pos_left s hdf_pos
      have hd₀_mul : d₀ * e₀ = d_f := Nat.div_mul_cancel he₀_dvd_df
      have hd₀_cop_s : d₀.Coprime s := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        have hgt : 1 < Nat.gcd d₀ s := by
          have := Nat.gcd_pos_of_pos_right d₀ hs; omega
        obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd d₀ s ≠ 1)
        have hq_d0 : q ∣ d₀ := dvd_trans hq_dvd (Nat.gcd_dvd_left d₀ s)
        have hq_s : q ∣ s := dvd_trans hq_dvd (Nat.gcd_dvd_right d₀ s)
        have hq_df : q ∣ d_f := dvd_trans hq_d0 ⟨e₀, hd₀_mul.symm⟩
        have hq_e0 : q ∣ e₀ := Nat.dvd_gcd hq_df hq_s
        have hq2 : q * q ∣ d_f := by
          rw [← hd₀_mul]; exact mul_dvd_mul hq_d0 hq_e0
        exact hq_prime.ne_one (Nat.isUnit_iff.mp (hsq q hq2))
      have hd₀_dvd_k1 : d₀ ∣ k₁ := hd₀_cop_s.dvd_of_dvd_mul_right (dvd_trans ⟨e₀, hd₀_mul.symm⟩ hdvd)
      have hF_eq : F = {(d₀, e₀)} := by
        ext ⟨d₁, e_s⟩
        simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, _, _, he_s, hd1_cop⟩, hmul⟩
          have he_eq : e_s = e₀ := by
            dsimp only [e₀]; rw [← hmul]
            refine Nat.dvd_antisymm (Nat.dvd_gcd (dvd_mul_left e_s d₁) he_s) ?_
            have hcop_g : (Nat.gcd (d₁ * e_s) s).Coprime d₁ :=
              hd1_cop.symm.coprime_dvd_left (Nat.gcd_dvd_right (d₁ * e_s) s)
            exact hcop_g.dvd_of_dvd_mul_left (Nat.gcd_dvd_left (d₁ * e_s) s)
          have hd_eq : d₁ = d₀ := by
            dsimp only [d₀]; rw [← he_eq, ← hmul, Nat.mul_div_cancel d₁ (Nat.pos_of_dvd_of_pos he_s hs)]
          exact ⟨hd_eq, he_eq⟩
        · rintro ⟨rfl, rfl⟩
          refine ⟨⟨⟨Nat.mem_divisors.mpr ⟨dvd_trans ⟨e₀, hd₀_mul.symm⟩ hdf_dvd, by omega⟩,
            Nat.mem_divisors.mpr ⟨dvd_trans he₀_dvd_df hdf_dvd, by omega⟩⟩,
            hd₀_mul ▸ hdf_dvd, hd₀_dvd_k1, he₀_dvd_s, hd₀_cop_s⟩, hd₀_mul⟩
      rw [hF_eq, Finset.sum_singleton, hd₀_mul]
    · rw [ite_eq_right hdvd]
      have hF_emp : F = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ⟨d₁, e_s⟩ hp
        obtain ⟨h1, hmul⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, _, hd1_k1, he_s, _⟩ := Finset.mem_filter.mp h1
        exact hdvd (hmul ▸ mul_dvd_mul hd1_k1 he_s)
      rw [hF_emp, Finset.sum_empty]
  · have hμ0 : ArithmeticFunction.moebius d_f = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
    have hL : (if d_f ∣ k₁ * s then ((ArithmeticFunction.moebius d_f : ℤ) : ℂ) else 0) = 0 := by
      rw [hμ0]; simp
    have hR : ∑ p ∈ F, ((ArithmeticFunction.moebius (p.1 * p.2) : ℤ) : ℂ) = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [(Finset.mem_filter.mp hp).2, hμ0]; simp
    rw [hL, hR]

end
end Bfi47
