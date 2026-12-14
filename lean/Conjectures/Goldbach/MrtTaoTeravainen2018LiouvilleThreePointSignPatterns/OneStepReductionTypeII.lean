import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionShift
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionCs4
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionDiff4
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionFourVar

/-!
# Type II Bilinear Major-Arc Extraction for Locally Quadratic Bohr Phases (Leng Prop 6.1)
-/

namespace MrtTt2018

open Finset

noncomputable section
/-! ## Master Shifted Type II Bilinear Major-Arc Theorem (Leng Prop 6.1) -/

private lemma eP_zmod_int_eq_eR (Q : ℕ) [NeZero Q] (ξ : ZMod Q) (z : ℤ) :
    eP Q (ξ * (z : ZMod Q)) = eR (((ξ.val : ℝ) / (Q : ℝ)) * (z : ℝ)) := by
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_natCast, eP_nat_mul_eq_eR]
  | negSucc n =>
    rw [Int.cast_negSucc, mul_neg, eP_neg, eP_nat_mul_eq_eR, ← eR_neg, Int.cast_negSucc]
    congr 1; push_cast; ring

set_option maxHeartbeats 800000 in
/-- Leng Proposition 6.1 (general bilinear map `bilMap W c_u c_v c_0`):
a large Type II bilinear correlation against `ψ (h_map ℓ m) * eR (φ (h_map ℓ m - t))`
forces a major-arc Diophantine bound on `quadBracket φ (W * a * b) (W * a * b)` for any
admissible grid step `(a, b)` and scale `(U_s, V_s)`. -/
theorem shifted_typeII_bilinear_major_arc {P : ℕ} [NeZero P] (S : Finset (ZMod P))
    {ρ : ℝ} (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ) (t : ZMod P)
    (ψ : ZMod P → ℂ) {M₁ : ℝ} (hM₁ : 0 < M₁)
    (hψ_b : ∀ z, ‖ψ z‖ ≤ 1)
    (hψ_supp : ∀ z, z - t ∉ BohrSet S (2 * ρ) → ψ z = 0)
    (hψ_L1 : fourierL1 P ψ ≤ M₁)
    {W : ℕ} (c_u c_v c_0 : ZMod P)
    {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K)
    (α β : ℕ → ℂ) (hα : ∀ ℓ ∈ Icc M (2 * M), ‖α ℓ‖ ≤ 1) (hβ : ∀ m ∈ Icc K (2 * K), ‖β m‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsum : δ * (M : ℝ) * (K : ℝ) ≤
      ‖∑ ℓ ∈ Icc M (2 * M), ∑ m ∈ Icc K (2 * K),
        α ℓ * β m * ψ (bilMap W c_u c_v c_0 ℓ m) * eR (φ (bilMap W c_u c_v c_0 ℓ m - t))‖)
    {a b U_s V_s : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hUs : 1 ≤ U_s) (hVs : 1 ≤ V_s)
    (hshift_bd : 4 * ((U_s * a : ℕ) : ℝ) * (K : ℝ) + 4 * ((V_s * b : ℕ) : ℝ) * (M : ℝ) ≤
      (δ / 4) * (M : ℝ) * (K : ℝ))
    (hab_bohr : ((U_s * V_s : ℕ) : ℝ) * bohrNorm (insert (1 : ZMod P) S) ((W * a * b : ℕ) : ZMod P) ≤ ρ)
    (hUs_big : (10 : ℝ) ^ 16 /
      ((δ / 8) ^ 16 / (729 * M₁ ^ 16 * (4 * Real.log ((4 * U_s : ℕ) : ℝ)) * (4 * Real.log ((4 * V_s : ℕ) : ℝ)))) ^ 12 ≤ (U_s : ℝ))
    (hVs_big : (10 : ℝ) ^ 16 /
      ((δ / 8) ^ 16 / (729 * M₁ ^ 16 * (4 * Real.log ((4 * U_s : ℕ) : ℝ)) * (4 * Real.log ((4 * V_s : ℕ) : ℝ)))) ^ 12 ≤ (V_s : ℝ)) :
    let δ_star := (δ / 8) ^ 16 /
      (729 * M₁ ^ 16 * (4 * Real.log ((4 * U_s : ℕ) : ℝ)) * (4 * Real.log ((4 * V_s : ℕ) : ℝ)))
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 2 * (10 : ℝ) ^ 14 / δ_star ^ 7 ∧
      torusDist ((q : ℝ) * quadBracket φ ((W * a * b : ℕ) : ZMod P) ((W * a * b : ℕ) : ZMod P)) ≤
        (10 : ℝ) ^ 40 / (δ_star ^ 22 * (U_s : ℝ) ^ 2 * (V_s : ℝ) ^ 2) := by
  classical
  intro δ_star
  set h_map : ℤ → ℤ → ZMod P := bilMap W c_u c_v c_0
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hUsR : (0 : ℝ) < (U_s : ℝ) := Nat.cast_pos.mpr hUs
  have hVsR : (0 : ℝ) < (V_s : ℝ) := Nat.cast_pos.mpr hVs
  have hlogU : 0 < 4 * Real.log ((4 * U_s : ℕ) : ℝ) := by
    have : (1 : ℝ) < ((4 * U_s : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 4 * U_s)
    exact mul_pos (by norm_num) (Real.log_pos this)
  have hlogV : 0 < 4 * Real.log ((4 * V_s : ℕ) : ℝ) := by
    have : (1 : ℝ) < ((4 * V_s : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 4 * V_s)
    exact mul_pos (by norm_num) (Real.log_pos this)
  have hδstar_pos : 0 < δ_star := by dsimp only [δ_star]; positivity
  -- Step 1: shift-averaging on `[M, 2M] × [K, 2K]`
  let α' : ℕ → ℂ := fun ℓ => if ℓ ∈ Icc M (2 * M) then α ℓ else 0
  let β' : ℕ → ℂ := fun m => if m ∈ Icc K (2 * K) then β m else 0
  let F_all : ℕ → ℕ → ℂ := fun ℓ m => ψ (h_map ℓ m) * eR (φ (h_map ℓ m - t))
  let g : ℕ → ℕ → ℂ := fun ℓ m => α' ℓ * β' m * F_all ℓ m
  have hg_le1 : ∀ ℓ m, ‖g ℓ m‖ ≤ 1 := fun ℓ m => by
    dsimp only [g, α', β', F_all]; rw [norm_mul, norm_mul, norm_mul, norm_eR, mul_one]
    have h1 : ‖if ℓ ∈ Icc M (2 * M) then α ℓ else 0‖ ≤ 1 := by
      split_ifs with h; exact hα ℓ h; simp
    have h2 : ‖if m ∈ Icc K (2 * K) then β m else 0‖ ≤ 1 := by
      split_ifs with h; exact hβ m h; simp
    have h12 : ‖if ℓ ∈ Icc M (2 * M) then α ℓ else 0‖ * ‖if m ∈ Icc K (2 * K) then β m else 0‖ ≤ 1 :=
      (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_mul h12 (hψ_b _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  set S₀ : ℂ := ∑ ℓ ∈ Icc M (2 * M), ∑ m ∈ Icc K (2 * K), g ℓ m
  have hS₀_lb : δ * (M : ℝ) * (K : ℝ) ≤ ‖S₀‖ := by
    have heq : S₀ = ∑ ℓ ∈ Icc M (2 * M), ∑ m ∈ Icc K (2 * K),
        α ℓ * β m * ψ (h_map ℓ m) * eR (φ (h_map ℓ m - t)) :=
      Finset.sum_congr rfl fun ℓ hℓ => Finset.sum_congr rfl fun m hm => by
        dsimp only [g, α', β', F_all]; simp only [hℓ, hm, ↓reduceIte]; ring
    rw [heq]; exact hsum
  have hex_lm : ∃ ℓ₀ ∈ Icc M (2 * M), ∃ m₀ ∈ Icc K (2 * K),
      (δ / 8) * (U_s : ℝ) * (V_s : ℝ) ≤
        ‖∑ u ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s,
          α' (ℓ₀ + u * a) * β' (m₀ + v * b) * F_all (ℓ₀ + u * a) (m₀ + v * b)‖ :=
    shift_average_box hM hK hUs hVs hδ g
      (fun ℓ m h => by
        rcases h with h1 | h1
        · dsimp only [g, α']; rw [ite_eq_right h1]; simp
        · dsimp only [g, β']; rw [ite_eq_right h1]; simp)
      hg_le1 hS₀_lb hshift_bd
  obtain ⟨ℓ₀, _, m₀, _, hlm_lb⟩ := hex_lm
  -- Step 2: 4-step Cauchy-Schwarz via `four_step_cs_box`
  obtain ⟨u₀, hu₀, v₀, hv₀, hcube_lb⟩ := four_step_cs_box hUs hVs
    (fun u => α' (ℓ₀ + u * a)) (fun v => β' (m₀ + v * b))
    (fun u _ => by dsimp only [α']; split_ifs with h; exact hα _ h; simp)
    (fun v _ => by dsimp only [β']; split_ifs with h; exact hβ _ h; simp)
    (fun u v => F_all (ℓ₀ + u * a) (m₀ + v * b)) (by positivity : 0 < δ / 8) hlm_lb
  have hu₀' := Finset.mem_range.mp hu₀; have hv₀' := Finset.mem_range.mp hv₀
  set I₁ : Finset ℤ := Icc (-(u₀ : ℤ)) ((U_s : ℤ) - 1 - (u₀ : ℤ))
  set J₁ : Finset ℤ := Icc (-(v₀ : ℤ)) ((V_s : ℤ) - 1 - (v₀ : ℤ))
  have hI₁_card : I₁.card = U_s := by dsimp [I₁]; rw [Int.card_Icc]; omega
  have hJ₁_card : J₁.card = V_s := by dsimp [J₁]; rw [Int.card_Icc]; omega
  -- Step 3: apply `locQuad_fourfold_diff_bilinear` and peel 16 `ψ` + 2 interval indicators
  set ab : ZMod P := ((W * a * b : ℕ) : ZMod P)
  set T4 := (I₁ ×ˢ I₁) ×ˢ (J₁ ×ˢ J₁)
  let h_pt : (Bool × Bool) × (Bool × Bool) → (ℤ × ℤ) × (ℤ × ℤ) → ZMod P := fun c p =>
    h_map ((ℓ₀ : ℤ) + ((u₀ : ℤ) + (if c.1.1 then p.1.1 else 0) + (if c.1.2 then p.1.2 else 0)) * (a : ℤ))
          ((m₀ : ℤ) + ((v₀ : ℤ) + (if c.2.1 then p.2.1 else 0) + (if c.2.2 then p.2.2 else 0)) * (b : ℤ))
  let ψ_c : (Bool × Bool) × (Bool × Bool) → ZMod P → ℂ := fun c z =>
    conjIf (xor c.1.1 (xor c.1.2 (xor c.2.1 c.2.2))) (ψ z)
  have : NeZero (4 * U_s) := ⟨by omega⟩
  have : NeZero (4 * V_s) := ⟨by omega⟩
  let indU : (ℤ × ℤ) × (ℤ × ℤ) → ℂ := fun p =>
    intervalInd (4 * U_s) U_s (2 * U_s - 1) (((u₀ : ℤ) + p.1.1 + p.1.2 + (U_s : ℤ) : ℤ) : ZMod (4 * U_s))
  let indV : (ℤ × ℤ) × (ℤ × ℤ) → ℂ := fun p =>
    intervalInd (4 * V_s) V_s (2 * V_s - 1) (((v₀ : ℤ) + p.2.1 + p.2.2 + (V_s : ℤ) : ℤ) : ZMod (4 * V_s))
  have hcube_rew :
      (∑ u₁ ∈ I₁, ∑ u₂ ∈ I₁, ∑ v₁ ∈ J₁, ∑ v₂ ∈ J₁,
        (if 0 ≤ (u₀ : ℤ) + u₁ + u₂ ∧ (u₀ : ℤ) + u₁ + u₂ < (U_s : ℤ) ∧
            0 ≤ (v₀ : ℤ) + v₁ + v₂ ∧ (v₀ : ℤ) + v₁ + v₂ < (V_s : ℤ) then
          ∏ ω₁ : Bool, ∏ ω₂ : Bool, ∏ η₁ : Bool, ∏ η₂ : Bool,
            conjIf (xor ω₁ (xor ω₂ (xor η₁ η₂)))
              (F_all (ℓ₀ + ((u₀ : ℤ) + (if ω₁ then u₁ else 0) + (if ω₂ then u₂ else 0)).toNat * a)
                     (m₀ + ((v₀ : ℤ) + (if η₁ then v₁ else 0) + (if η₂ then v₂ else 0)).toNat * b))
        else 0)) =
      ∑ p ∈ T4, indU p * (indV p * ((∏ c : (Bool × Bool) × (Bool × Bool), ψ_c c (h_pt c p)) *
        eR (2 * (p.1.1 : ℝ) * (p.1.2 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ) * quadBracket φ ab ab))) := by
    simp only [T4, Finset.sum_product]
    refine Finset.sum_congr rfl fun u₁ hu₁ => Finset.sum_congr rfl fun u₂ hu₂ =>
      Finset.sum_congr rfl fun v₁ hv₁ => Finset.sum_congr rfl fun v₂ hv₂ => ?_
    have hu₁I := mem_Icc.mp hu₁; have hu₂I := mem_Icc.mp hu₂
    have hv₁I := mem_Icc.mp hv₁; have hv₂I := mem_Icc.mp hv₂
    have hindU_eq : indU ((u₁, u₂), (v₁, v₂)) =
        if 0 ≤ (u₀ : ℤ) + u₁ + u₂ ∧ (u₀ : ℤ) + u₁ + u₂ < (U_s : ℤ) then (1 : ℂ) else 0 := by
      dsimp only [indU, intervalInd]
      have hpos : 0 ≤ (u₀ : ℤ) + u₁ + u₂ + (U_s : ℤ) := by omega
      have hlt : ((u₀ : ℤ) + u₁ + u₂ + (U_s : ℤ)).toNat < 4 * U_s := by omega
      have hcast : (((u₀ : ℤ) + u₁ + u₂ + (U_s : ℤ) : ℤ) : ZMod (4 * U_s)) =
          ((((u₀ : ℤ) + u₁ + u₂ + (U_s : ℤ)).toNat : ℕ) : ZMod (4 * U_s)) := by
        conv_rhs => rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos]
      rw [hcast, ZMod.val_natCast_of_lt hlt]
      by_cases h : 0 ≤ (u₀ : ℤ) + u₁ + u₂ ∧ (u₀ : ℤ) + u₁ + u₂ < (U_s : ℤ)
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
    have hindV_eq : indV ((u₁, u₂), (v₁, v₂)) =
        if 0 ≤ (v₀ : ℤ) + v₁ + v₂ ∧ (v₀ : ℤ) + v₁ + v₂ < (V_s : ℤ) then (1 : ℂ) else 0 := by
      dsimp only [indV, intervalInd]
      have hpos : 0 ≤ (v₀ : ℤ) + v₁ + v₂ + (V_s : ℤ) := by omega
      have hlt : ((v₀ : ℤ) + v₁ + v₂ + (V_s : ℤ)).toNat < 4 * V_s := by omega
      have hcast : (((v₀ : ℤ) + v₁ + v₂ + (V_s : ℤ) : ℤ) : ZMod (4 * V_s)) =
          ((((v₀ : ℤ) + v₁ + v₂ + (V_s : ℤ)).toNat : ℕ) : ZMod (4 * V_s)) := by
        conv_rhs => rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos]
      rw [hcast, ZMod.val_natCast_of_lt hlt]
      by_cases h : 0 ≤ (v₀ : ℤ) + v₁ + v₂ ∧ (v₀ : ℤ) + v₁ + v₂ < (V_s : ℤ)
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
    rw [hindU_eq, hindV_eq]
    by_cases hcond : 0 ≤ (u₀ : ℤ) + u₁ + u₂ ∧ (u₀ : ℤ) + u₁ + u₂ < (U_s : ℤ) ∧
        0 ≤ (v₀ : ℤ) + v₁ + v₂ ∧ (v₀ : ℤ) + v₁ + v₂ < (V_s : ℤ)
    · rw [ite_eq_left hcond, ite_eq_left ⟨hcond.1, hcond.2.1⟩, ite_eq_left hcond.2.2, one_mul, one_mul]
      have hpt_eq : ∀ ω₁ ω₂ η₁ η₂ : Bool,
          h_map ((ℓ₀ + ((u₀ : ℤ) + (if ω₁ then u₁ else 0) + (if ω₂ then u₂ else 0)).toNat * a : ℕ) : ℤ)
                ((m₀ + ((v₀ : ℤ) + (if η₁ then v₁ else 0) + (if η₂ then v₂ else 0)).toNat * b : ℕ) : ℤ) =
          h_pt ((ω₁, ω₂), (η₁, η₂)) ((u₁, u₂), (v₁, v₂)) := by
        intro ω₁ ω₂ η₁ η₂
        have hu_nn : 0 ≤ (u₀ : ℤ) + (if ω₁ then u₁ else 0) + (if ω₂ then u₂ else 0) := by
          cases ω₁ <;> cases ω₂ <;> simp <;> omega
        have hv_nn : 0 ≤ (v₀ : ℤ) + (if η₁ then v₁ else 0) + (if η₂ then v₂ else 0) := by
          cases η₁ <;> cases η₂ <;> simp <;> omega
        dsimp only [h_pt]
        congr 1
        · push_cast; rw [Int.toNat_of_nonneg hu_nn]
        · push_cast; rw [Int.toNat_of_nonneg hv_nn]
      have hprod_split :
          (∏ ω₁ : Bool, ∏ ω₂ : Bool, ∏ η₁ : Bool, ∏ η₂ : Bool,
            conjIf (xor ω₁ (xor ω₂ (xor η₁ η₂)))
              (F_all (ℓ₀ + ((u₀ : ℤ) + (if ω₁ then u₁ else 0) + (if ω₂ then u₂ else 0)).toNat * a)
                     (m₀ + ((v₀ : ℤ) + (if η₁ then v₁ else 0) + (if η₂ then v₂ else 0)).toNat * b))) =
          (∏ c : (Bool × Bool) × (Bool × Bool), ψ_c c (h_pt c ((u₁, u₂), (v₁, v₂)))) *
          eR (∑ ω₁ : Bool, ∑ ω₂ : Bool, ∑ η₁ : Bool, ∑ η₂ : Bool,
            sign4 ω₁ ω₂ η₁ η₂ * φ (h_pt ((ω₁, ω₂), (η₁, η₂)) ((u₁, u₂), (v₁, v₂)) - t)) := by
        have hterm : ∀ ω₁ ω₂ η₁ η₂ : Bool,
            conjIf (xor ω₁ (xor ω₂ (xor η₁ η₂)))
              (F_all (ℓ₀ + ((u₀ : ℤ) + (if ω₁ then u₁ else 0) + (if ω₂ then u₂ else 0)).toNat * a)
                     (m₀ + ((v₀ : ℤ) + (if η₁ then v₁ else 0) + (if η₂ then v₂ else 0)).toNat * b)) =
            ψ_c ((ω₁, ω₂), (η₁, η₂)) (h_pt ((ω₁, ω₂), (η₁, η₂)) ((u₁, u₂), (v₁, v₂))) *
              eR (sign4 ω₁ ω₂ η₁ η₂ * φ (h_pt ((ω₁, ω₂), (η₁, η₂)) ((u₁, u₂), (v₁, v₂)) - t)) := by
          intro ω₁ ω₂ η₁ η₂
          dsimp only [F_all, ψ_c, sign4]; rw [hpt_eq, conjIf_mul, conjIf_eR]
        have heR_prod : ∀ {β : Type} (s : Finset β) (f : β → ℝ),
            ∏ x ∈ s, eR (f x) = eR (∑ x ∈ s, f x) := by
          intro β s f; induction s using Finset.induction_on with
          | empty => simp [eR_zero]
          | insert x t hxt ih => rw [Finset.prod_insert hxt, Finset.sum_insert hxt, eR_add, ih]
        have hprod_b4 : ∀ (f : (Bool × Bool) × (Bool × Bool) → ℂ),
            (∏ ω₁ : Bool, ∏ ω₂ : Bool, ∏ η₁ : Bool, ∏ η₂ : Bool, f ((ω₁, ω₂), (η₁, η₂))) =
            ∏ c : (Bool × Bool) × (Bool × Bool), f c := by
          intro f; symm
          rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun ω₁ _ => Finset.prod_congr rfl fun ω₂ _ => ?_
          exact Fintype.prod_prod_type _
        simp_rw [hterm, Finset.prod_mul_distrib, heR_prod]
        rw [hprod_b4 (fun c => ψ_c c (h_pt c ((u₁, u₂), (v₁, v₂))))]
      rw [hprod_split]
      by_cases hall : ∀ ω₁ ω₂ η₁ η₂ : Bool,
          h_pt ((ω₁, ω₂), (η₁, η₂)) ((u₁, u₂), (v₁, v₂)) - t ∈ BohrSet S (2 * ρ)
      · congr 1
        have hpt_bil : ∀ ω₁ ω₂ η₁ η₂ : Bool,
            bilMap W c_u c_v c_0
              (((ℓ₀ : ℤ) + (u₀ : ℤ) * (a : ℤ)) + (if ω₁ then u₁ * (a : ℤ) else 0) + (if ω₂ then u₂ * (a : ℤ) else 0))
              (((m₀ : ℤ) + (v₀ : ℤ) * (b : ℤ)) + (if η₁ then v₁ * (b : ℤ) else 0) + (if η₂ then v₂ * (b : ℤ) else 0)) =
            h_pt ((ω₁, ω₂), (η₁, η₂)) ((u₁, u₂), (v₁, v₂)) := by
          intro ω₁ ω₂ η₁ η₂; dsimp only [h_pt, h_map]
          have hA : ((ℓ₀ : ℤ) + (u₀ : ℤ) * (a : ℤ)) + (if ω₁ then u₁ * (a : ℤ) else 0) +
              (if ω₂ then u₂ * (a : ℤ) else 0) =
              (ℓ₀ : ℤ) + ((u₀ : ℤ) + (if ω₁ then u₁ else 0) + (if ω₂ then u₂ else 0)) * (a : ℤ) := by
            cases ω₁ <;> cases ω₂ <;> (try simp only [Bool.false_eq_true, ↓reduceIte]) <;> ring
          have hB : ((m₀ : ℤ) + (v₀ : ℤ) * (b : ℤ)) + (if η₁ then v₁ * (b : ℤ) else 0) +
              (if η₂ then v₂ * (b : ℤ) else 0) =
              (m₀ : ℤ) + ((v₀ : ℤ) + (if η₁ then v₁ else 0) + (if η₂ then v₂ else 0)) * (b : ℤ) := by
            cases η₁ <;> cases η₂ <;> (try simp only [Bool.false_eq_true, ↓reduceIte]) <;> ring
          rw [hA, hB]
        have h16' : ∀ ω₁ ω₂ η₁ η₂ : Bool,
            bilMap W c_u c_v c_0
              (((ℓ₀ : ℤ) + (u₀ : ℤ) * (a : ℤ)) + (if ω₁ then u₁ * (a : ℤ) else 0) + (if ω₂ then u₂ * (a : ℤ) else 0))
              (((m₀ : ℤ) + (v₀ : ℤ) * (b : ℤ)) + (if η₁ then v₁ * (b : ℤ) else 0) + (if η₂ then v₂ * (b : ℤ) else 0)) - t ∈
            BohrSet S (2 * ρ) := fun ω₁ ω₂ η₁ η₂ => by rw [hpt_bil]; exact hall ω₁ ω₂ η₁ η₂
        have hab_st : ∀ s : ℕ, s ≤ max u₁.natAbs u₂.natAbs * max v₁.natAbs v₂.natAbs →
            (s : ZMod P) * ab ∈ BohrSet S ρ := by
          intro s hs
          have hs_le : s ≤ U_s * V_s := hs.trans (Nat.mul_le_mul (by omega) (by omega))
          have hsub_S : BohrSet (insert (1 : ZMod P) S) ρ ⊆ BohrSet S ρ := fun x hx =>
            mem_bohrSet.mpr fun ξ hξ => mem_bohrSet.mp hx ξ (Finset.mem_insert_of_mem hξ)
          refine hsub_S ((bohrNorm_le_iff_mem_bohrSet _ hρ.le _).mp ?_)
          calc bohrNorm (insert 1 S) ((s : ZMod P) * ab)
              ≤ (s : ℝ) * bohrNorm (insert 1 S) ab := bohrNorm_nat_mul_le _ s ab
            _ ≤ ((U_s * V_s : ℕ) : ℝ) * bohrNorm (insert 1 S) ab :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hs_le) (bohrNorm_nonneg _ _)
            _ ≤ ρ := hab_bohr
        have hdiff4 := locQuad_fourfold_diff_bilinear hρ hφ t W a b c_u c_v c_0
          ((ℓ₀ : ℤ) + (u₀ : ℤ) * (a : ℤ)) ((m₀ : ℤ) + (v₀ : ℤ) * (b : ℤ)) u₁ u₂ v₁ v₂ h16' hab_st
        rw [← hdiff4]
        congr 1
        refine Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun ω₂ _ =>
          Finset.sum_congr rfl fun η₁ _ => Finset.sum_congr rfl fun η₂ _ => ?_
        rw [hpt_bil]
      · push Not at hall
        obtain ⟨ω₁, ω₂, η₁, η₂, hnot⟩ := hall
        have hzero : ∏ c : (Bool × Bool) × (Bool × Bool), ψ_c c (h_pt c ((u₁, u₂), (v₁, v₂))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ ((ω₁, ω₂), (η₁, η₂))) (by
            dsimp only [ψ_c]; rw [hψ_supp _ hnot]; cases xor ω₁ (xor ω₂ (xor η₁ η₂)) <;> simp [conjIf])
        rw [hzero, zero_mul, zero_mul]
    · rw [ite_eq_right hcond]
      by_cases h1 : 0 ≤ (u₀ : ℤ) + u₁ + u₂ ∧ (u₀ : ℤ) + u₁ + u₂ < (U_s : ℤ)
      · have h2 : ¬ (0 ≤ (v₀ : ℤ) + v₁ + v₂ ∧ (v₀ : ℤ) + v₁ + v₂ < (V_s : ℤ)) := fun h => hcond ⟨h1.1, h1.2, h⟩
        rw [ite_eq_right h2]; simp
      · rw [ite_eq_right h1]; simp
  rw [hcube_rew] at hcube_lb
  -- Peel `indU`, `indV`, and the 16 `ψ_c` factors
  obtain ⟨ξU, hξU⟩ := fourier_peel_one T4 (intervalInd (4 * U_s) U_s (2 * U_s - 1)) hlogU
    (fourierL1_interval_le (by omega) U_s (2 * U_s - 1))
    (fun p => (((u₀ : ℤ) + p.1.1 + p.1.2 + (U_s : ℤ) : ℤ) : ZMod (4 * U_s))) _ hcube_lb
  have hrewU : ∑ p ∈ T4,
        eP (4 * U_s) (ξU * (((u₀ : ℤ) + p.1.1 + p.1.2 + (U_s : ℤ) : ℤ) : ZMod (4 * U_s))) *
          (indV p * ((∏ c : (Bool × Bool) × (Bool × Bool), ψ_c c (h_pt c p)) *
            eR (2 * (p.1.1 : ℝ) * (p.1.2 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ) * quadBracket φ ab ab))) =
      ∑ p ∈ T4, indV p *
        (eP (4 * U_s) (ξU * (((u₀ : ℤ) + p.1.1 + p.1.2 + (U_s : ℤ) : ℤ) : ZMod (4 * U_s))) *
          ((∏ c : (Bool × Bool) × (Bool × Bool), ψ_c c (h_pt c p)) *
            eR (2 * (p.1.1 : ℝ) * (p.1.2 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ) * quadBracket φ ab ab))) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hrewU] at hξU
  obtain ⟨ξV, hξV⟩ := fourier_peel_one T4 (intervalInd (4 * V_s) V_s (2 * V_s - 1)) hlogV
    (fourierL1_interval_le (by omega) V_s (2 * V_s - 1))
    (fun p => (((v₀ : ℤ) + p.2.1 + p.2.2 + (V_s : ℤ) : ℤ) : ZMod (4 * V_s))) _ hξU
  have hrewV : ∑ p ∈ T4,
        eP (4 * V_s) (ξV * (((v₀ : ℤ) + p.2.1 + p.2.2 + (V_s : ℤ) : ℤ) : ZMod (4 * V_s))) *
          (eP (4 * U_s) (ξU * (((u₀ : ℤ) + p.1.1 + p.1.2 + (U_s : ℤ) : ℤ) : ZMod (4 * U_s))) *
            ((∏ c : (Bool × Bool) × (Bool × Bool), ψ_c c (h_pt c p)) *
              eR (2 * (p.1.1 : ℝ) * (p.1.2 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ) * quadBracket φ ab ab))) =
      ∑ p ∈ T4, (∏ c : (Bool × Bool) × (Bool × Bool), ψ_c c (h_pt c p)) *
        (eP (4 * U_s) (ξU * (((u₀ : ℤ) + p.1.1 + p.1.2 + (U_s : ℤ) : ℤ) : ZMod (4 * U_s))) *
         eP (4 * V_s) (ξV * (((v₀ : ℤ) + p.2.1 + p.2.2 + (V_s : ℤ) : ℤ) : ZMod (4 * V_s))) *
         eR (2 * (p.1.1 : ℝ) * (p.1.2 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ) * quadBracket φ ab ab)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hrewV] at hξV
  obtain ⟨ξψ, hξψ⟩ := fourier_peel_finset T4 (Finset.univ : Finset ((Bool × Bool) × (Bool × Bool)))
    ψ_c hM₁ (fun c _ => by dsimp [ψ_c]; rw [fourierL1_conjIf]; exact hψ_L1) h_pt _ _ hξV
  have hcard16 : (Finset.univ : Finset ((Bool × Bool) × (Bool × Bool))).card = 16 := by decide
  rw [hcard16] at hξψ
  have hlb_star : δ_star * (U_s : ℝ) ^ 2 * (V_s : ℝ) ^ 2 ≤
      ‖∑ p ∈ T4, (∏ c : (Bool × Bool) × (Bool × Bool), eP P (ξψ c * h_pt c p)) *
        (eP (4 * U_s) (ξU * (((u₀ : ℤ) + p.1.1 + p.1.2 + (U_s : ℤ) : ℤ) : ZMod (4 * U_s))) *
         eP (4 * V_s) (ξV * (((v₀ : ℤ) + p.2.1 + p.2.2 + (V_s : ℤ) : ℤ) : ZMod (4 * V_s))) *
         eR (2 * (p.1.1 : ℝ) * (p.1.2 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ) * quadBracket φ ab ab))‖ := by
    refine le_trans ?_ hξψ
    dsimp only [δ_star]; field_simp [hM₁.ne', hlogU.ne', hlogV.ne']; rfl
  -- Collect bilinear + linear phases in `(u₁, u₂, v₁, v₂)` and apply `four_var_exp_sum_major_arc`
  let sA : ℤ := (ℓ₀ : ℤ) + (u₀ : ℤ) * (a : ℤ)
  let sB : ℤ := (m₀ : ℤ) + (v₀ : ℤ) * (b : ℤ)
  let c11 : ℝ := ∑ c : (Bool × Bool) × (Bool × Bool),
    if c.1.1 && c.2.1 then (((ξψ c * ab).val : ℝ) / (P : ℝ)) else 0
  let c12 : ℝ := ∑ c : (Bool × Bool) × (Bool × Bool),
    if c.1.1 && c.2.2 then (((ξψ c * ab).val : ℝ) / (P : ℝ)) else 0
  let c21 : ℝ := ∑ c : (Bool × Bool) × (Bool × Bool),
    if c.1.2 && c.2.1 then (((ξψ c * ab).val : ℝ) / (P : ℝ)) else 0
  let c22 : ℝ := ∑ c : (Bool × Bool) × (Bool × Bool),
    if c.1.2 && c.2.2 then (((ξψ c * ab).val : ℝ) / (P : ℝ)) else 0
  let linU_coeff : (Bool × Bool) × (Bool × Bool) → ℝ := fun c =>
    (((ξψ c * (((W : ZMod P) * (sB : ZMod P) + c_u) * (a : ZMod P))).val : ℝ) / (P : ℝ))
  let linV_coeff : (Bool × Bool) × (Bool × Bool) → ℝ := fun c =>
    (((ξψ c * (((W : ZMod P) * (sA : ZMod P) + c_v) * (b : ZMod P))).val : ℝ) / (P : ℝ))
  let d1_c : ℝ := ((ξU.val : ℝ) / ((4 * U_s : ℕ) : ℝ)) +
    ∑ c : (Bool × Bool) × (Bool × Bool), if c.1.1 then linU_coeff c else 0
  let d2_c : ℝ := ((ξU.val : ℝ) / ((4 * U_s : ℕ) : ℝ)) +
    ∑ c : (Bool × Bool) × (Bool × Bool), if c.1.2 then linU_coeff c else 0
  let e1_c : ℝ := ((ξV.val : ℝ) / ((4 * V_s : ℕ) : ℝ)) +
    ∑ c : (Bool × Bool) × (Bool × Bool), if c.2.1 then linV_coeff c else 0
  let e2_c : ℝ := ((ξV.val : ℝ) / ((4 * V_s : ℕ) : ℝ)) +
    ∑ c : (Bool × Bool) × (Bool × Bool), if c.2.2 then linV_coeff c else 0
  let C0 : ℂ := eP (4 * U_s) (ξU * (((u₀ : ℤ) + (U_s : ℤ) : ℤ) : ZMod (4 * U_s))) *
    eP (4 * V_s) (ξV * (((v₀ : ℤ) + (V_s : ℤ) : ℤ) : ZMod (4 * V_s))) *
    ∏ c : (Bool × Bool) × (Bool × Bool), eP P (ξψ c * h_map sA sB)
  have hC0_norm : ‖C0‖ = 1 := by
    dsimp only [C0]; rw [norm_mul, norm_mul, norm_eP, norm_eP, norm_prod]
    simp [norm_eP]
  have hphase_eq :
      ∑ p ∈ T4, (∏ c : (Bool × Bool) × (Bool × Bool), eP P (ξψ c * h_pt c p)) *
        (eP (4 * U_s) (ξU * (((u₀ : ℤ) + p.1.1 + p.1.2 + (U_s : ℤ) : ℤ) : ZMod (4 * U_s))) *
         eP (4 * V_s) (ξV * (((v₀ : ℤ) + p.2.1 + p.2.2 + (V_s : ℤ) : ℤ) : ZMod (4 * V_s))) *
         eR (2 * (p.1.1 : ℝ) * (p.1.2 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ) * quadBracket φ ab ab)) =
      C0 * ∑ u₁ ∈ I₁, ∑ u₂ ∈ I₁, ∑ v₁ ∈ J₁, ∑ v₂ ∈ J₁,
        eR ((2 * quadBracket φ ab ab) * (u₁ : ℝ) * (u₂ : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) +
          c11 * (u₁ : ℝ) * (v₁ : ℝ) + c12 * (u₁ : ℝ) * (v₂ : ℝ) +
          c21 * (u₂ : ℝ) * (v₁ : ℝ) + c22 * (u₂ : ℝ) * (v₂ : ℝ) +
          d1_c * (u₁ : ℝ) + d2_c * (u₂ : ℝ) + e1_c * (v₁ : ℝ) + e2_c * (v₂ : ℝ)) := by
    simp only [T4, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ =>
      Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
    have heP_c : ∀ c : (Bool × Bool) × (Bool × Bool),
        eP P (ξψ c * h_pt c ((u₁, u₂), (v₁, v₂))) =
        eP P (ξψ c * h_map sA sB) *
          eR ((if c.1.1 && c.2.1 then (((ξψ c * ab).val : ℝ) / (P : ℝ)) else 0) * (u₁ : ℝ) * (v₁ : ℝ) +
              (if c.1.1 && c.2.2 then (((ξψ c * ab).val : ℝ) / (P : ℝ)) else 0) * (u₁ : ℝ) * (v₂ : ℝ) +
              (if c.1.2 && c.2.1 then (((ξψ c * ab).val : ℝ) / (P : ℝ)) else 0) * (u₂ : ℝ) * (v₁ : ℝ) +
              (if c.1.2 && c.2.2 then (((ξψ c * ab).val : ℝ) / (P : ℝ)) else 0) * (u₂ : ℝ) * (v₂ : ℝ) +
              (if c.1.1 then linU_coeff c else 0) * (u₁ : ℝ) +
              (if c.1.2 then linU_coeff c else 0) * (u₂ : ℝ) +
              (if c.2.1 then linV_coeff c else 0) * (v₁ : ℝ) +
              (if c.2.2 then linV_coeff c else 0) * (v₂ : ℝ)) := by
      intro c
      have harg : ξψ c * h_pt c ((u₁, u₂), (v₁, v₂)) =
          ξψ c * h_map sA sB +
          (if c.1.1 && c.2.1 then (ξψ c * ab) * ((u₁ * v₁ : ℤ) : ZMod P) else 0) +
          (if c.1.1 && c.2.2 then (ξψ c * ab) * ((u₁ * v₂ : ℤ) : ZMod P) else 0) +
          (if c.1.2 && c.2.1 then (ξψ c * ab) * ((u₂ * v₁ : ℤ) : ZMod P) else 0) +
          (if c.1.2 && c.2.2 then (ξψ c * ab) * ((u₂ * v₂ : ℤ) : ZMod P) else 0) +
          (if c.1.1 then (ξψ c * (((W : ZMod P) * (sB : ZMod P) + c_u) * (a : ZMod P))) * (u₁ : ZMod P) else 0) +
          (if c.1.2 then (ξψ c * (((W : ZMod P) * (sB : ZMod P) + c_u) * (a : ZMod P))) * (u₂ : ZMod P) else 0) +
          (if c.2.1 then (ξψ c * (((W : ZMod P) * (sA : ZMod P) + c_v) * (b : ZMod P))) * (v₁ : ZMod P) else 0) +
          (if c.2.2 then (ξψ c * (((W : ZMod P) * (sA : ZMod P) + c_v) * (b : ZMod P))) * (v₂ : ZMod P) else 0) := by
        rcases c with ⟨⟨ω₁, ω₂⟩, ⟨η₁, η₂⟩⟩
        dsimp only [h_pt, h_map, bilMap, sA, sB, ab]
        cases ω₁ <;> cases ω₂ <;> cases η₁ <;> cases η₂ <;> simp <;> push_cast <;> ring
      rw [harg]
      simp only [eP_add]
      have hite : ∀ (q : Bool) (ξ : ZMod P) (z : ℤ),
          eP P (if q then ξ * (z : ZMod P) else 0) = eR ((if q then ((ξ.val : ℝ) / (P : ℝ)) else 0) * (z : ℝ)) := by
        intro q ξ z; cases q
        · simp [eP_zero, eR_zero]
        · simp [eP_zmod_int_eq_eR]
      simp only [hite]
      rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
        ← eR_add, ← eR_add, ← eR_add, ← eR_add, ← eR_add, ← eR_add, ← eR_add]
      congr 2; push_cast; dsimp only [linU_coeff, linV_coeff]; ring
    have hprod_c : ∏ c : (Bool × Bool) × (Bool × Bool), eP P (ξψ c * h_pt c ((u₁, u₂), (v₁, v₂))) =
        (∏ c : (Bool × Bool) × (Bool × Bool), eP P (ξψ c * h_map sA sB)) *
        eR (c11 * (u₁ : ℝ) * (v₁ : ℝ) + c12 * (u₁ : ℝ) * (v₂ : ℝ) +
            c21 * (u₂ : ℝ) * (v₁ : ℝ) + c22 * (u₂ : ℝ) * (v₂ : ℝ) +
            (∑ c, if c.1.1 then linU_coeff c else 0) * (u₁ : ℝ) +
            (∑ c, if c.1.2 then linU_coeff c else 0) * (u₂ : ℝ) +
            (∑ c, if c.2.1 then linV_coeff c else 0) * (v₁ : ℝ) +
            (∑ c, if c.2.2 then linV_coeff c else 0) * (v₂ : ℝ)) := by
      simp_rw [heP_c, Finset.prod_mul_distrib]
      congr 1
      have heR_prod : ∀ {β : Type} (s : Finset β) (f : β → ℝ),
          ∏ x ∈ s, eR (f x) = eR (∑ x ∈ s, f x) := by
        intro β s f; induction s using Finset.induction_on with
        | empty => simp [eR_zero]
        | insert x t hxt ih => rw [Finset.prod_insert hxt, Finset.sum_insert hxt, eR_add, ih]
      refine (heR_prod Finset.univ _).trans ?_
      congr 1
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, c11, c12, c21, c22]
    have heU : eP (4 * U_s) (ξU * (((u₀ : ℤ) + u₁ + u₂ + (U_s : ℤ) : ℤ) : ZMod (4 * U_s))) =
        eP (4 * U_s) (ξU * (((u₀ : ℤ) + (U_s : ℤ) : ℤ) : ZMod (4 * U_s))) *
          eR (((ξU.val : ℝ) / ((4 * U_s : ℕ) : ℝ)) * (u₁ : ℝ) +
              ((ξU.val : ℝ) / ((4 * U_s : ℕ) : ℝ)) * (u₂ : ℝ)) := by
      have harg : ξU * (((u₀ : ℤ) + u₁ + u₂ + (U_s : ℤ) : ℤ) : ZMod (4 * U_s)) =
          ξU * (((u₀ : ℤ) + (U_s : ℤ) : ℤ) : ZMod (4 * U_s)) + ξU * (u₁ : ZMod (4 * U_s)) +
          ξU * (u₂ : ZMod (4 * U_s)) := by push_cast; ring
      rw [harg, eP_add, eP_add, eP_zmod_int_eq_eR (4 * U_s) ξU u₁, eP_zmod_int_eq_eR (4 * U_s) ξU u₂,
        mul_assoc, ← eR_add]
    have heV : eP (4 * V_s) (ξV * (((v₀ : ℤ) + v₁ + v₂ + (V_s : ℤ) : ℤ) : ZMod (4 * V_s))) =
        eP (4 * V_s) (ξV * (((v₀ : ℤ) + (V_s : ℤ) : ℤ) : ZMod (4 * V_s))) *
          eR (((ξV.val : ℝ) / ((4 * V_s : ℕ) : ℝ)) * (v₁ : ℝ) +
              ((ξV.val : ℝ) / ((4 * V_s : ℕ) : ℝ)) * (v₂ : ℝ)) := by
      have harg : ξV * (((v₀ : ℤ) + v₁ + v₂ + (V_s : ℤ) : ℤ) : ZMod (4 * V_s)) =
          ξV * (((v₀ : ℤ) + (V_s : ℤ) : ℤ) : ZMod (4 * V_s)) + ξV * (v₁ : ZMod (4 * V_s)) +
          ξV * (v₂ : ZMod (4 * V_s)) := by push_cast; ring
      rw [harg, eP_add, eP_add, eP_zmod_int_eq_eR (4 * V_s) ξV v₁, eP_zmod_int_eq_eR (4 * V_s) ξV v₂,
        mul_assoc, ← eR_add]
    rw [hprod_c, heU, heV]; dsimp only [C0]
    have hmerge :
        eR (c11 * (u₁ : ℝ) * (v₁ : ℝ) + c12 * (u₁ : ℝ) * (v₂ : ℝ) +
            c21 * (u₂ : ℝ) * (v₁ : ℝ) + c22 * (u₂ : ℝ) * (v₂ : ℝ) +
            (∑ c, if c.1.1 then linU_coeff c else 0) * (u₁ : ℝ) +
            (∑ c, if c.1.2 then linU_coeff c else 0) * (u₂ : ℝ) +
            (∑ c, if c.2.1 then linV_coeff c else 0) * (v₁ : ℝ) +
            (∑ c, if c.2.2 then linV_coeff c else 0) * (v₂ : ℝ)) *
        eR (((ξU.val : ℝ) / ((4 * U_s : ℕ) : ℝ)) * (u₁ : ℝ) +
            ((ξU.val : ℝ) / ((4 * U_s : ℕ) : ℝ)) * (u₂ : ℝ)) *
        eR (((ξV.val : ℝ) / ((4 * V_s : ℕ) : ℝ)) * (v₁ : ℝ) +
            ((ξV.val : ℝ) / ((4 * V_s : ℕ) : ℝ)) * (v₂ : ℝ)) *
        eR (2 * (u₁ : ℝ) * (u₂ : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) * quadBracket φ ab ab) =
        eR ((2 * quadBracket φ ab ab) * (u₁ : ℝ) * (u₂ : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) +
          c11 * (u₁ : ℝ) * (v₁ : ℝ) + c12 * (u₁ : ℝ) * (v₂ : ℝ) +
          c21 * (u₂ : ℝ) * (v₁ : ℝ) + c22 * (u₂ : ℝ) * (v₂ : ℝ) +
          d1_c * (u₁ : ℝ) + d2_c * (u₂ : ℝ) + e1_c * (v₁ : ℝ) + e2_c * (v₂ : ℝ)) := by
      rw [← eR_add, ← eR_add, ← eR_add]; congr 1; dsimp only [d1_c, d2_c, e1_c, e2_c]; ring
    linear_combination
      eP (4 * U_s) (ξU * (((u₀ : ℤ) + (U_s : ℤ) : ℤ) : ZMod (4 * U_s))) *
      eP (4 * V_s) (ξV * (((v₀ : ℤ) + (V_s : ℤ) : ℤ) : ZMod (4 * V_s))) *
      (∏ c : (Bool × Bool) × (Bool × Bool), eP P (ξψ c * h_map sA sB)) * hmerge
  rw [hphase_eq, norm_mul, hC0_norm, one_mul] at hlb_star
  have hδstar_le1 : δ_star ≤ 1 := by
    have htriv : ‖∑ u₁ ∈ I₁, ∑ u₂ ∈ I₁, ∑ v₁ ∈ J₁, ∑ v₂ ∈ J₁,
          eR ((2 * quadBracket φ ab ab) * (u₁ : ℝ) * (u₂ : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) +
            c11 * (u₁ : ℝ) * (v₁ : ℝ) + c12 * (u₁ : ℝ) * (v₂ : ℝ) +
            c21 * (u₂ : ℝ) * (v₁ : ℝ) + c22 * (u₂ : ℝ) * (v₂ : ℝ) +
            d1_c * (u₁ : ℝ) + d2_c * (u₂ : ℝ) + e1_c * (v₁ : ℝ) + e2_c * (v₂ : ℝ))‖ ≤
        (U_s : ℝ) ^ 2 * (V_s : ℝ) ^ 2 := by
      calc _ ≤ ∑ _u₁ ∈ I₁, ∑ _u₂ ∈ I₁, ∑ _v₁ ∈ J₁, ∑ _v₂ ∈ J₁, (1 : ℝ) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => by rw [norm_eR]))))
        _ = (U_s : ℝ) ^ 2 * (V_s : ℝ) ^ 2 := by simp [hI₁_card, hJ₁_card]; ring
    nlinarith [mul_pos (sq_pos_of_pos hUsR) (sq_pos_of_pos hVsR)]
  obtain ⟨q, hq1, hq_le, htd⟩ := four_var_exp_sum_major_arc
    (by omega) (by omega) (by omega) (by omega) hI₁_card hI₁_card hJ₁_card hJ₁_card
    hδstar_pos hδstar_le1 hUs_big hVs_big
    (2 * quadBracket φ ab ab) c11 c12 c21 c22 d1_c d2_c e1_c e2_c hlb_star
  refine ⟨2 * q, by omega, ?_, ?_⟩
  · push_cast
    linarith [show 2 * ((10 : ℝ) ^ 14 / δ_star ^ 7) = 2 * (10 : ℝ) ^ 14 / δ_star ^ 7 by ring]
  · have heq : ((2 * q : ℕ) : ℝ) * quadBracket φ ab ab = (q : ℝ) * (2 * quadBracket φ ab ab) := by
      push_cast; ring
    rwa [heq]

end

end MrtTt2018
