import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSeamBoxFI

/-!
# Type II Dispersion Seam Separation & Single-`t₀` QLS Reduction (`TypeIIDispersionSeamSepFI`)

Decouples the swapped seam sum `GoodSwapSum` on a single Gauss-reduced congruence class
`S ⊆ boxPrimOdd L ∩ Λ(p^2, t₀)` with fixed residue `a % 4 = c₄` and fixed sign `(0 < a) = s_pos`:
1. `seamSpinFac_rank1_of_same_mod4_sign`: on any pair `(z₁, z₂)` with `z₁.1 % 4 = z₂.1 % 4` and
   same sign, every cross-factor in `seamSpinFac` (including `intSign Δ'`) cancels identically to `+1`,
   making `seamSpinFac` strictly rank-1 (`seamSpinF1 * seamSpinF2`).
2. `seam_goodSwap_sub_mainSep_norm_le`: exact cancellation of `seamGoodSwapSum - seamMainSepSum`
   on good pairs with good `u`, and `τ(|Δ|)^5` bound on all remaining pairs.
3. `seam_main_sep_single_t0_qls_bound`: factors squarefree `r_sf = r₁ * r₃ * r₂'`, absorbs
   `Q := g * 2^{e'} * lcm(k^2, h) * m'^2 * r₁ * r₃` into `seam_box_full_swapped_bilinear_le`, and
   bounds `‖seamMainSepSum‖` using `card_good_t0_u_dvd_le`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical
open Complex Real

/-! ### Section 1: Swapped Term Definitions, Rank-1 Spin Collapse, and Pointwise Bounds -/

/-- The 9-factor spin/reciprocity sign from `seam_good_pair_swap_bound` for a fixed `(g, e)`. -/
noncomputable def seamSpinFac (g e : ℕ) (z₁ z₂ : ℤ × ℤ) : ℤ :=
  let z₁' : GaussianInt := ⟨z₁.1 / (g : ℤ), z₁.2⟩
  let z₂' : GaussianInt := ⟨z₂.1 / (g : ℤ), z₂.2⟩
  let Δ' := gImDet z₁' z₂'
  jacobiSym (intSign Δ') z₁'.re.natAbs * jacobiSym (-1) z₁'.re.natAbs *
  jacobiSym ((2 ^ e : ℕ) : ℤ) z₁'.re.natAbs *
  jacobiSym (intSign Δ') z₂'.re.natAbs * jacobiSym ((2 ^ e : ℕ) : ℤ) z₂'.re.natAbs *
  jacobiSym (intSign z₂'.re) z₁'.re.natAbs * jacobiSym (intSign z₁'.re) z₂'.re.natAbs *
  (if z₁'.re.natAbs % 4 = 3 ∧ z₂'.re.natAbs % 4 = 3 then -1 else 1) *
  gSpin z₁' * gSpin z₂'

/-- First rank-1 spin factor (depends only on `g, e, z₁`). -/
noncomputable def seamSpinF1 (g e : ℕ) (z₁ : ℤ × ℤ) : ℤ :=
  let z₁' : GaussianInt := ⟨z₁.1 / (g : ℤ), z₁.2⟩
  jacobiSym (-1) z₁'.re.natAbs * jacobiSym ((2 ^ e : ℕ) : ℤ) z₁'.re.natAbs *
  (if z₁'.re.natAbs % 4 = 3 then -1 else 1) * gSpin z₁'

/-- Second rank-1 spin factor (depends only on `g, e, z₂`). -/
noncomputable def seamSpinF2 (g e : ℕ) (z₂ : ℤ × ℤ) : ℤ :=
  let z₂' : GaussianInt := ⟨z₂.1 / (g : ℤ), z₂.2⟩
  jacobiSym ((2 ^ e : ℕ) : ℤ) z₂'.re.natAbs * gSpin z₂'

/-- Exact Gauss-reduced basis `(v₁, v₂)` of `Λ(p^2, t₀)` chosen via `exists_gauss_reduced_basis`. -/
noncomputable def seamBasis (p t₀ : ℕ) (hp : 1 ≤ p) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let hex := exists_gauss_reduced_basis (p ^ 2) t₀ (by nlinarith)
  (Classical.choose hex, Classical.choose (Classical.choose_spec hex))

lemma seamBasis_spec (p t₀ : ℕ) (hp : 1 ≤ p) :
    let v₁ := (seamBasis p t₀ hp).1
    let v₂ := (seamBasis p t₀ hp).2
    InCongLattice (p ^ 2) t₀ v₁ ∧ InCongLattice (p ^ 2) t₀ v₂ ∧ z2Det v₁ v₂ = ((p ^ 2 : ℕ) : ℤ) ∧
    0 < z2NormSq v₁ ∧ z2NormSq v₁ ≤ z2NormSq v₂ ∧
    2 * |z2Dot v₁ v₂| ≤ z2NormSq v₁ ∧
    3 * z2NormSq v₁ * z2NormSq v₂ ≤ 4 * ((p ^ 2 : ℕ) : ℤ) ^ 2 := by
  unfold seamBasis
  exact Classical.choose_spec (Classical.choose_spec (exists_gauss_reduced_basis (p ^ 2) t₀ (by nlinarith)))

/-- First Gauss-reduced coordinate `u` of `z ∈ Λ(p^2, t₀)`. -/
noncomputable def seamUCoord (p t₀ : ℕ) (hp : 1 ≤ p) (z : ℤ × ℤ) : ℤ :=
  z2Det z (seamBasis p t₀ hp).2 / ((p ^ 2 : ℕ) : ℤ)

/-- Second Gauss-reduced coordinate `v` of `z ∈ Λ(p^2, t₀)`. -/
noncomputable def seamVCoord (p t₀ : ℕ) (hp : 1 ≤ p) (z : ℤ × ℤ) : ℤ :=
  z2Det (seamBasis p t₀ hp).1 z / ((p ^ 2 : ℕ) : ℤ)

/-- Parameterized swapped summand with optional extra filter `P_r h m' k r_sf` on `r_sf`. -/
noncomputable def seamFSwapGen (D p B_sq T_bad R_small R_hi g e : ℕ)
    (P_r : ℕ → ℕ → ℕ → ℕ → Prop) (z₁ z₂ : ℤ × ℤ) : ℂ :=
  let z₁' : GaussianInt := ⟨z₁.1 / (g : ℤ), z₁.2⟩
  let z₂' : GaussianInt := ⟨z₂.1 / (g : ℤ), z₂.2⟩
  let Δ' := gImDet z₁' z₂'
  let q_odd := Δ'.natAbs / (2 ^ e * p ^ 2)
  (seamSpinFac g e z₁ z₂ : ℂ) *
    ∑ h ∈ g.divisors, (ArithmeticFunction.moebius h : ℂ) *
      ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
        ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
          ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
              r.divisors.card ≤ T_bad ∧ P_r h m' k r),
            if (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd then
              ((Real.exp (-(Real.log (((q_odd / (m' ^ 2 * r_sf) : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
              (jacobiSym (z₁'.re * z₂'.re) r_sf : ℂ)
            else 0

/-- Full swapped summand `F_swap(g, e; z₁, z₂)` from `seam_good_pair_swap_bound`. -/
noncomputable def seamFSwap (D p B_sq T_bad R_small R_hi g e : ℕ) (z₁ z₂ : ℤ × ℤ) : ℂ :=
  seamFSwapGen D p B_sq T_bad R_small R_hi g e (fun _ _ _ _ => True) z₁ z₂

/-- Truncated swapped summand restricting `r₃ := gcd(r_sf / gcd(r_sf, g * Q_div), |u₁|) ≤ B_u`. -/
noncomputable def seamFSwapTrunc (D p B_sq T_bad R_small R_hi B_u t₀ g e : ℕ) (hp : 1 ≤ p)
    (z₁ z₂ : ℤ × ℤ) : ℂ :=
  seamFSwapGen D p B_sq T_bad R_small R_hi g e
    (fun h m' k r_sf =>
      Nat.gcd (r_sf / Nat.gcd r_sf (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) (seamUCoord p t₀ hp z₁).natAbs ≤ B_u)
    z₁ z₂

private lemma abs_jacobiSym_le_one_R (a : ℤ) (b : ℕ) : |(jacobiSym a b : ℝ)| ≤ 1 := by
  rcases jacobiSym.trichotomy a b with h | h | h <;> (rw [h]; norm_num)

private lemma abs_gSpin_le_one_R (z : GaussianInt) : |(gSpin z : ℝ)| ≤ 1 := by
  unfold gSpin; exact abs_jacobiSym_le_one_R _ _

lemma seamSpinF1_abs_le_one (g e : ℕ) (z₁ : ℤ × ℤ) : |(seamSpinF1 g e z₁ : ℝ)| ≤ 1 := by
  unfold seamSpinF1; dsimp only; push_cast
  have hprod : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → |x * y| ≤ 1 := fun x y hx hy => by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
  have h3 : |(if (z₁.1 / (g : ℤ)).natAbs % 4 = 3 then (-1 : ℝ) else 1)| ≤ 1 := by split_ifs <;> norm_num
  exact hprod _ _ (hprod _ _ (hprod _ _ (abs_jacobiSym_le_one_R _ _) (abs_jacobiSym_le_one_R _ _)) h3)
    (abs_gSpin_le_one_R _)

lemma seamSpinF2_abs_le_one (g e : ℕ) (z₂ : ℤ × ℤ) : |(seamSpinF2 g e z₂ : ℝ)| ≤ 1 := by
  unfold seamSpinF2; dsimp only; rw [Int.cast_mul, abs_mul]
  have h1 := abs_jacobiSym_le_one_R ((2 ^ e : ℕ) : ℤ) (z₂.1 / (g : ℤ)).natAbs
  have h2 := abs_gSpin_le_one_R ⟨z₂.1 / (g : ℤ), z₂.2⟩
  calc |(jacobiSym ((2 ^ e : ℕ) : ℤ) (z₂.1 / (g : ℤ)).natAbs : ℝ)| * |(gSpin ⟨z₂.1 / (g : ℤ), z₂.2⟩ : ℝ)|
      ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 1 := by ring

lemma seamSpinFac_abs_le_one (g e : ℕ) (z₁ z₂ : ℤ × ℤ) : |(seamSpinFac g e z₁ z₂ : ℝ)| ≤ 1 := by
  unfold seamSpinFac; dsimp only; push_cast
  have hprod : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → |x * y| ≤ 1 := fun x y hx hy => by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
  have hite : |(if (z₁.1 / (g : ℤ)).natAbs % 4 = 3 ∧ (z₂.1 / (g : ℤ)).natAbs % 4 = 3 then (-1 : ℝ) else 1)| ≤ 1 := by
    split_ifs <;> norm_num
  exact hprod _ _ (hprod _ _ (hprod _ _ (hprod _ _ (hprod _ _ (hprod _ _ (hprod _ _ (hprod _ _ (hprod _ _
    (abs_jacobiSym_le_one_R _ _) (abs_jacobiSym_le_one_R _ _))
    (abs_jacobiSym_le_one_R _ _)) (abs_jacobiSym_le_one_R _ _))
    (abs_jacobiSym_le_one_R _ _)) (abs_jacobiSym_le_one_R _ _))
    (abs_jacobiSym_le_one_R _ _)) hite) (abs_gSpin_le_one_R _)) (abs_gSpin_le_one_R _)

/-- On any pair `(z₁, z₂)` with `Odd |z₁.1|`, `Odd |z₂.1|`, `z₁.1 % 4 = z₂.1 % 4`,
`(0 < z₁.1) = (0 < z₂.1)`, and `Odd g` dividing both `z₁.1` and `z₂.1`, the 9-factor
`seamSpinFac g e z₁ z₂` collapses strictly to `seamSpinF1 g e z₁ * seamSpinF2 g e z₂`! -/
lemma seamSpinFac_rank1_of_same_mod4_sign {g e : ℕ} (hg_odd : Odd g) {z₁ z₂ : ℤ × ℤ}
    (hodd₁ : Odd z₁.1.natAbs) (hodd₂ : Odd z₂.1.natAbs)
    (hdvd₁ : (g : ℤ) ∣ z₁.1) (hdvd₂ : (g : ℤ) ∣ z₂.1)
    (hmod4 : z₁.1 % 4 = z₂.1 % 4) (hsgn : (0 < z₁.1) = (0 < z₂.1)) :
    seamSpinFac g e z₁ z₂ = seamSpinF1 g e z₁ * seamSpinF2 g e z₂ := by
  unfold seamSpinFac seamSpinF1 seamSpinF2
  set a₁ : ℤ := z₁.1 / (g : ℤ)
  set a₂ : ℤ := z₂.1 / (g : ℤ)
  set z₁' : GaussianInt := ⟨a₁, z₁.2⟩
  set z₂' : GaussianInt := ⟨a₂, z₂.2⟩
  have hg_pos : 0 < g := by rcases hg_odd with ⟨k, hk⟩; omega
  have hmul₁ : (g : ℤ) * a₁ = z₁.1 := Int.mul_ediv_cancel' hdvd₁
  have hmul₂ : (g : ℤ) * a₂ = z₂.1 := Int.mul_ediv_cancel' hdvd₂
  have ha₁_odd : Odd a₁.natAbs := by
    have hna : g * a₁.natAbs = z₁.1.natAbs := by
      have := congr_arg Int.natAbs hmul₁; simpa [Int.natAbs_mul] using this
    exact (Nat.odd_mul.mp (hna.symm ▸ hodd₁)).2
  have ha₂_odd : Odd a₂.natAbs := by
    have hna : g * a₂.natAbs = z₂.1.natAbs := by
      have := congr_arg Int.natAbs hmul₂; simpa [Int.natAbs_mul] using this
    exact (Nat.odd_mul.mp (hna.symm ▸ hodd₂)).2
  have ha₁_ne : a₁ ≠ 0 := by intro h0; rw [h0] at ha₁_odd; simp at ha₁_odd
  have ha₂_ne : a₂ ≠ 0 := by intro h0; rw [h0] at ha₂_odd; simp at ha₂_odd
  have h4_dvd_diff : (4 : ℤ) ∣ (a₁ - a₂) := by
    have h1 : (4 : ℤ) ∣ (z₁.1 - z₂.1) :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod4)
    have h2 : (4 : ℤ) ∣ (g : ℤ) * (a₁ - a₂) := by
      have hid : (g : ℤ) * (a₁ - a₂) = z₁.1 - z₂.1 := by linarith
      rwa [hid]
    have hcop : IsCoprime (4 : ℤ) (g : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have : Int.gcd (4 : ℤ) (g : ℤ) = Nat.gcd 4 g := by simp [Int.gcd]
      rw [this]
      rcases hg_odd with ⟨k, hk⟩
      have h2g : Nat.Coprime 2 g := by rw [hk]; exact Nat.coprime_two_left.mpr (odd_two_mul_add_one k)
      have h4g : Nat.Coprime (2 ^ 2) g := h2g.pow_left 2
      simpa using h4g.gcd_eq_one
    exact hcop.dvd_of_dvd_mul_left h2
  have hsgn_a : (0 < a₁) = (0 < a₂) := by
    have hgZ : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg_pos
    have h1 : 0 < z₁.1 ↔ 0 < a₁ := by rw [← hmul₁]; exact mul_pos_iff_of_pos_left hgZ
    have h2 : 0 < z₂.1 ↔ 0 < a₂ := by rw [← hmul₂]; exact mul_pos_iff_of_pos_left hgZ
    exact propext (h1.symm.trans ((eq_iff_iff.mp hsgn).trans h2))
  have hnat_mod4 : a₁.natAbs % 4 = a₂.natAbs % 4 := by
    have h4_abs : (4 : ℤ) ∣ ((a₁.natAbs : ℤ) - (a₂.natAbs : ℤ)) := by
      by_cases hpos₁ : 0 < a₁
      · have hpos₂ : 0 < a₂ := (eq_iff_iff.mp hsgn_a).mp hpos₁
        rw [Int.natAbs_of_nonneg hpos₁.le, Int.natAbs_of_nonneg hpos₂.le]; exact h4_dvd_diff
      · have hneg₁ : a₁ < 0 := lt_of_le_of_ne (not_lt.mp hpos₁) ha₁_ne
        have hneg₂ : a₂ < 0 := lt_of_le_of_ne (not_lt.mp (mt (eq_iff_iff.mp hsgn_a).mpr hpos₁)) ha₂_ne
        rw [Int.ofNat_natAbs_of_nonpos hneg₁.le, Int.ofNat_natAbs_of_nonpos hneg₂.le]
        have hid : -a₁ - -a₂ = -(a₁ - a₂) := by ring
        rw [hid]; exact dvd_neg.mpr h4_dvd_diff
    have hmodZ : (a₁.natAbs : ℤ) % 4 = (a₂.natAbs : ℤ) % 4 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h4_abs)
    omega
  have hpair_sgn : ∀ s : ℤ, (s = 1 ∨ s = -1) → jacobiSym s a₁.natAbs * jacobiSym s a₂.natAbs = 1 := by
    intro s hs
    rcases hs with rfl | rfl
    · simp [jacobiSym.one_left]
    · rw [jacobiSym.at_neg_one ha₁_odd, jacobiSym.at_neg_one ha₂_odd]
      have hchi : ZMod.χ₄ (a₁.natAbs : ZMod 4) = ZMod.χ₄ (a₂.natAbs : ZMod 4) := by
        have h1 : (a₁.natAbs : ZMod 4) = (a₂.natAbs : ZMod 4) := by
          rw [ZMod.natCast_eq_natCast_iff']; exact hnat_mod4
        exact congr_arg ZMod.χ₄ h1
      rw [hchi]
      have hsq : ZMod.χ₄ (a₂.natAbs : ZMod 4) = 1 ∨ ZMod.χ₄ (a₂.natAbs : ZMod 4) = -1 := by
        have h2 : a₂.natAbs % 4 = 1 ∨ a₂.natAbs % 4 = 3 := by rcases ha₂_odd with ⟨m, hm⟩; omega
        have hc : (a₂.natAbs : ZMod 4) = ((a₂.natAbs % 4 : ℕ) : ZMod 4) := by
          rw [ZMod.natCast_eq_natCast_iff']; exact (Nat.mod_mod _ _).symm
        rcases h2 with h | h
        · left; rw [hc, h]; decide
        · right; rw [hc, h]; decide
      rcases hsq with h | h <;> rw [h] <;> norm_num
  have hint_sgn_eq : intSign a₁ = intSign a₂ := by
    unfold intSign
    have h1 : (0 ≤ a₁) ↔ (0 < a₁) := ⟨fun h => lt_of_le_of_ne h ha₁_ne.symm, le_of_lt⟩
    have h2 : (0 ≤ a₂) ↔ (0 < a₂) := ⟨fun h => lt_of_le_of_ne h ha₂_ne.symm, le_of_lt⟩
    by_cases hp1 : 0 < a₁
    · have hp2 : 0 < a₂ := (eq_iff_iff.mp hsgn_a).mp hp1
      rw [if_pos (h1.mpr hp1), if_pos (h2.mpr hp2)]
    · have hp2 : ¬ 0 < a₂ := mt (eq_iff_iff.mp hsgn_a).mpr hp1
      rw [if_neg (mt h1.mp hp1), if_neg (mt h2.mp hp2)]
  have hDelta_cancel : jacobiSym (intSign (gImDet z₁' z₂')) a₁.natAbs *
      jacobiSym (intSign (gImDet z₁' z₂')) a₂.natAbs = 1 :=
    hpair_sgn _ (by unfold intSign; split_ifs <;> simp)
  have ha_cancel : jacobiSym (intSign a₂) a₁.natAbs * jacobiSym (intSign a₁) a₂.natAbs = 1 := by
    rw [← hint_sgn_eq]; exact hpair_sgn _ (by unfold intSign; split_ifs <;> simp)
  have hite_eq : (if a₁.natAbs % 4 = 3 ∧ a₂.natAbs % 4 = 3 then (-1 : ℤ) else 1) =
      (if a₁.natAbs % 4 = 3 then (-1 : ℤ) else 1) := by
    by_cases h : a₁.natAbs % 4 = 3 <;> simp [h, hnat_mod4.symm]
  dsimp only [z₁', z₂']
  rw [hite_eq]
  calc jacobiSym (intSign (gImDet z₁' z₂')) a₁.natAbs * jacobiSym (-1) a₁.natAbs *
        jacobiSym ((2 ^ e : ℕ) : ℤ) a₁.natAbs *
        jacobiSym (intSign (gImDet z₁' z₂')) a₂.natAbs * jacobiSym ((2 ^ e : ℕ) : ℤ) a₂.natAbs *
        jacobiSym (intSign a₂) a₁.natAbs * jacobiSym (intSign a₁) a₂.natAbs *
        (if a₁.natAbs % 4 = 3 then -1 else 1) * gSpin z₁' * gSpin z₂'
      = (jacobiSym (intSign (gImDet z₁' z₂')) a₁.natAbs * jacobiSym (intSign (gImDet z₁' z₂')) a₂.natAbs) *
        (jacobiSym (intSign a₂) a₁.natAbs * jacobiSym (intSign a₁) a₂.natAbs) *
        ((jacobiSym (-1) a₁.natAbs * jacobiSym ((2 ^ e : ℕ) : ℤ) a₁.natAbs *
          (if a₁.natAbs % 4 = 3 then -1 else 1) * gSpin z₁') *
         (jacobiSym ((2 ^ e : ℕ) : ℤ) a₂.natAbs * gSpin z₂')) := by ring
    _ = 1 * 1 * ((jacobiSym (-1) a₁.natAbs * jacobiSym ((2 ^ e : ℕ) : ℤ) a₁.natAbs *
          (if a₁.natAbs % 4 = 3 then -1 else 1) * gSpin z₁') *
         (jacobiSym ((2 ^ e : ℕ) : ℤ) a₂.natAbs * gSpin z₂')) := by rw [hDelta_cancel, ha_cancel]
    _ = _ := by ring

/-- Pointwise divisor bound `‖seamFSwapGen ... P_r z₁ z₂‖ ≤ τ(|Δ|)^3` for any filter `P_r`. -/
lemma seamFSwapGen_norm_le {D p B_sq T_bad R_small R_hi g e : ℕ}
    (P_r : ℕ → ℕ → ℕ → ℕ → Prop) (hg : 1 ≤ g) (hp : 1 ≤ p) {z₁ z₂ : ℤ × ℤ}
    (hdet_ne : z2Det z₁ z₂ ≠ 0) (hdvd₁ : (g : ℤ) ∣ z₁.1) (hdvd₂ : (g : ℤ) ∣ z₂.1)
    (he_dvd : (2 ^ e * p ^ 2) ∣ (gImDet ⟨z₁.1 / (g : ℤ), z₁.2⟩ ⟨z₂.1 / (g : ℤ), z₂.2⟩).natAbs) :
    ‖seamFSwapGen D p B_sq T_bad R_small R_hi g e P_r z₁ z₂‖ ≤
      ((z2Det z₁ z₂).natAbs.divisors.card : ℝ) ^ 3 := by
  unfold seamFSwapGen; dsimp only
  set z₁' : GaussianInt := ⟨z₁.1 / (g : ℤ), z₁.2⟩
  set z₂' : GaussianInt := ⟨z₂.1 / (g : ℤ), z₂.2⟩
  set Δ' := gImDet z₁' z₂'
  set Δ := (z2Det z₁ z₂).natAbs
  set q_odd := Δ'.natAbs / (2 ^ e * p ^ 2)
  have hΔ_pos : 0 < Δ := Int.natAbs_pos.mpr hdet_ne
  have hg_mul : (g : ℤ) * Δ' = z2Det z₁ z₂ := by
    dsimp only [Δ', z₁', z₂']; unfold gImDet z2Det
    simp only [Zsqrtd.im_mul, Zsqrtd.star_mk]
    have h1 : (g : ℤ) * (z₁.1 / (g : ℤ)) = z₁.1 := Int.mul_ediv_cancel' hdvd₁
    have h2 : (g : ℤ) * (z₂.1 / (g : ℤ)) = z₂.1 := Int.mul_ediv_cancel' hdvd₂
    have hmul : (g : ℤ) * ((z₁.1 / (g : ℤ)) * z₂.2 + -z₁.2 * (z₂.1 / (g : ℤ))) =
        ((g : ℤ) * (z₁.1 / (g : ℤ))) * z₂.2 - z₁.2 * ((g : ℤ) * (z₂.1 / (g : ℤ))) := by ring
    rw [hmul, h1, h2]
  have hΔ_eq : g * Δ'.natAbs = Δ := by
    have := congr_arg Int.natAbs hg_mul; simpa [Int.natAbs_mul] using this
  have hq_dvd_Δ : q_odd ∣ Δ := (Nat.div_dvd_of_dvd he_dvd).trans ⟨g, by rw [mul_comm, hΔ_eq]⟩
  have hg_dvd_Δ : g ∣ Δ := ⟨Δ'.natAbs, hΔ_eq.symm⟩
  have htau_g : (g.divisors.card : ℝ) ≤ (Δ.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hΔ_pos.ne' hg_dvd_Δ)
  rw [norm_mul, Complex.norm_intCast]
  have hsp := seamSpinFac_abs_le_one g e z₁ z₂
  have hsum_h : ‖∑ h ∈ g.divisors, (ArithmeticFunction.moebius h : ℂ) *
      ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
        ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
          ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
              r.divisors.card ≤ T_bad ∧ P_r h m' k r),
            if (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd then
              ((Real.exp (-(Real.log (((q_odd / (m' ^ 2 * r_sf) : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
              (jacobiSym (z₁'.re * z₂'.re) r_sf : ℂ)
            else 0‖ ≤ (Δ.divisors.card : ℝ) ^ 3 := by
    refine (norm_sum_le _ _).trans ?_
    have hper_h : ∀ h ∈ g.divisors,
        ‖(ArithmeticFunction.moebius h : ℂ) *
          ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
            ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
              ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                  r.divisors.card ≤ T_bad ∧ P_r h m' k r),
                if (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd then
                  ((Real.exp (-(Real.log (((q_odd / (m' ^ 2 * r_sf) : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
                  (jacobiSym (z₁'.re * z₂'.re) r_sf : ℂ)
                else 0‖ ≤ (Δ.divisors.card : ℝ) ^ 2 := by
      intro h _
      rw [norm_mul, Complex.norm_intCast]
      have hmu_h : |(ArithmeticFunction.moebius h : ℝ)| ≤ 1 := by
        by_cases hs : Squarefree h
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; push_cast; simp
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
      have hsw : (∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
            ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
              ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                  r.divisors.card ≤ T_bad ∧ P_r h m' k r),
                if (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd then
                  ((Real.exp (-(Real.log (((q_odd / (m' ^ 2 * r_sf) : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
                  (jacobiSym (z₁'.re * z₂'.re) r_sf : ℂ)
                else 0) =
          ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
            ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
              ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                  r.divisors.card ≤ T_bad ∧ P_r h m' k r),
                if (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd then
                  ((Real.exp (-(Real.log (((q_odd / (m' ^ 2 * r_sf) : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
                  (jacobiSym (z₁'.re * z₂'.re) r_sf : ℂ)
                else 0 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun k _ => (Finset.mul_sum _ _ _).symm)
      rw [hsw]
      have hk_bound : ‖∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
            ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
              ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                  r.divisors.card ≤ T_bad ∧ P_r h m' k r),
                if (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd then
                  ((Real.exp (-(Real.log (((q_odd / (m' ^ 2 * r_sf) : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
                  (jacobiSym (z₁'.re * z₂'.re) r_sf : ℂ)
                else 0‖ ≤ (Δ.divisors.card : ℝ) ^ 2 := by
        refine (norm_sum_le _ _).trans ?_
        have hfilt_k : (∑ k ∈ oddSqf B_sq, ‖(ArithmeticFunction.moebius k : ℂ) *
              ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                    r.divisors.card ≤ T_bad ∧ P_r h m' k r),
                  if (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd then
                    ((Real.exp (-(Real.log (((q_odd / (m' ^ 2 * r_sf) : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
                    (jacobiSym (z₁'.re * z₂'.re) r_sf : ℂ)
                  else 0‖) =
            ∑ k ∈ (oddSqf B_sq).filter (fun k => k ∣ q_odd), ‖(ArithmeticFunction.moebius k : ℂ) *
              ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                    r.divisors.card ≤ T_bad ∧ P_r h m' k r),
                  if (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd then
                    ((Real.exp (-(Real.log (((q_odd / (m' ^ 2 * r_sf) : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
                    (jacobiSym (z₁'.re * z₂'.re) r_sf : ℂ)
                  else 0‖ := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) (fun k hk hnot => ?_)
          have hnd : ¬ k ∣ q_odd := fun hd => hnot (Finset.mem_filter.mpr ⟨hk, hd⟩)
          have h0 : (∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
              ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                  r.divisors.card ≤ T_bad ∧ P_r h m' k r),
                if (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd then
                  ((Real.exp (-(Real.log (((q_odd / (m' ^ 2 * r_sf) : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
                  (jacobiSym (z₁'.re * z₂'.re) r_sf : ℂ)
                else 0) = 0 := Finset.sum_eq_zero (fun m' _ => Finset.sum_eq_zero (fun r_sf _ =>
            if_neg (fun hdvd => hnd ((dvd_pow_self k (by norm_num : 2 ≠ 0)).trans
              ((Nat.dvd_lcm_left (k ^ 2) h).trans ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans hdvd)))))))
          rw [h0, mul_zero, norm_zero]
        rw [hfilt_k]
        have hper_k : ∀ k ∈ (oddSqf B_sq).filter (fun k => k ∣ q_odd),
            ‖(ArithmeticFunction.moebius k : ℂ) *
              ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                    r.divisors.card ≤ T_bad ∧ P_r h m' k r),
                  if (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd then
                    ((Real.exp (-(Real.log (((q_odd / (m' ^ 2 * r_sf) : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
                    (jacobiSym (z₁'.re * z₂'.re) r_sf : ℂ)
                  else 0‖ ≤ (Δ.divisors.card : ℝ) := by
          intro k _
          rw [norm_mul, Complex.norm_intCast]
          have hmu_k : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
            by_cases hs : Squarefree k
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; push_cast; simp
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
          set S_mr := (((Finset.Icc 1 B_sq).filter Odd).sigma (fun m' =>
            (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
              r.divisors.card ≤ T_bad ∧ P_r h m' k r))).filter
              (fun x => (Nat.lcm (k ^ 2) h * x.1 ^ 2 * x.2) ∣ q_odd)
          have hnorm_mr : ‖∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
              ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                  r.divisors.card ≤ T_bad ∧ P_r h m' k r),
                if (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd then
                  ((Real.exp (-(Real.log (((q_odd / (m' ^ 2 * r_sf) : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
                  (jacobiSym (z₁'.re * z₂'.re) r_sf : ℂ)
                else 0‖ ≤ (S_mr.card : ℝ) := by
            have hsig : (∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                    r.divisors.card ≤ T_bad ∧ P_r h m' k r),
                  if (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd then
                    ((Real.exp (-(Real.log (((q_odd / (m' ^ 2 * r_sf) : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
                    (jacobiSym (z₁'.re * z₂'.re) r_sf : ℂ)
                  else 0) =
                ∑ x ∈ S_mr,
                  ((Real.exp (-(Real.log (((q_odd / (x.1 ^ 2 * x.2) : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
                  (jacobiSym (z₁'.re * z₂'.re) x.2 : ℂ) := by
              symm
              exact (Finset.sum_filter _ _).trans (Finset.sum_sigma _ _ _)
            rw [hsig]
            refine (norm_sum_le _ _).trans ?_
            refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) (fun x _ => ?_)).trans (by simp)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Complex.norm_intCast]
            have he1 : Real.exp (-(Real.log (((q_odd / (x.1 ^ 2 * x.2) : ℕ) : ℝ) / (D : ℝ)) ^ 2)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
            have hj1 := abs_jacobiSym_le_one_R (z₁'.re * z₂'.re) x.2
            nlinarith [Real.exp_nonneg (-(Real.log (((q_odd / (x.1 ^ 2 * x.2) : ℕ) : ℝ) / (D : ℝ)) ^ 2)),
              abs_nonneg (jacobiSym (z₁'.re * z₂'.re) x.2 : ℝ)]
          have hcard_mr : S_mr.card ≤ Δ.divisors.card := by
            refine Finset.card_le_card_of_injOn (fun x => x.1 ^ 2 * x.2) ?_ ?_
            · intro x hx
              rcases Finset.mem_filter.mp hx with ⟨_, hdvd⟩
              have hd1 : x.1 ^ 2 * x.2 ∣ q_odd := by
                have hid : Nat.lcm (k ^ 2) h * x.1 ^ 2 * x.2 = Nat.lcm (k ^ 2) h * (x.1 ^ 2 * x.2) := by ring
                rw [hid] at hdvd; exact (dvd_mul_left _ _).trans hdvd
              exact Nat.mem_divisors.mpr ⟨hd1.trans hq_dvd_Δ, hΔ_pos.ne'⟩
            · intro x₁ hx₁ x₂ hx₂ heq
              have hx1m := Finset.mem_sigma.mp (Finset.mem_filter.mp hx₁).1
              have hx2m := Finset.mem_sigma.mp (Finset.mem_filter.mp hx₂).1
              have hm1 : 1 ≤ x₁.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx1m.1).1).1
              have hm2 : 1 ≤ x₂.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx2m.1).1).1
              have hsq1 : Squarefree x₁.2 := by
                have := (Finset.mem_filter.mp hx1m.2).1; simp only [oddSqf, Finset.mem_filter] at this; exact this.2.2
              have hsq2 : Squarefree x₂.2 := by
                have := (Finset.mem_filter.mp hx2m.2).1; simp only [oddSqf, Finset.mem_filter] at this; exact this.2.2
              obtain ⟨h1, h2⟩ := sqf_decomp_seam_unique hm1 hm2 hsq1 hsq2 heq
              exact Sigma.ext h1 (heq_of_eq h2)
          have hmr_le : (S_mr.card : ℝ) ≤ (Δ.divisors.card : ℝ) := by exact_mod_cast hcard_mr
          nlinarith [norm_nonneg (∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
              ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                  r.divisors.card ≤ T_bad ∧ P_r h m' k r),
                if (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd then
                  ((Real.exp (-(Real.log (((q_odd / (m' ^ 2 * r_sf) : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
                  (jacobiSym (z₁'.re * z₂'.re) r_sf : ℂ)
                else 0), abs_nonneg (ArithmeticFunction.moebius k : ℝ)]
        have hk_card : (((oddSqf B_sq).filter (fun k => k ∣ q_odd)).card : ℝ) ≤ (Δ.divisors.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (fun k hk =>
            Nat.mem_divisors.mpr ⟨Nat.dvd_trans (Finset.mem_filter.mp hk).2 hq_dvd_Δ, hΔ_pos.ne'⟩)
        calc (∑ k ∈ (oddSqf B_sq).filter (fun k => k ∣ q_odd), _)
            ≤ ∑ _k ∈ (oddSqf B_sq).filter (fun k => k ∣ q_odd), (Δ.divisors.card : ℝ) := Finset.sum_le_sum hper_k
          _ = (((oddSqf B_sq).filter (fun k => k ∣ q_odd)).card : ℝ) * (Δ.divisors.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Δ.divisors.card : ℝ) * (Δ.divisors.card : ℝ) :=
              mul_le_mul_of_nonneg_right hk_card (Nat.cast_nonneg _)
          _ = (Δ.divisors.card : ℝ) ^ 2 := by ring
      nlinarith [norm_nonneg (∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
            ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
              ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                  r.divisors.card ≤ T_bad ∧ P_r h m' k r),
                if (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd then
                  ((Real.exp (-(Real.log (((q_odd / (m' ^ 2 * r_sf) : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
                  (jacobiSym (z₁'.re * z₂'.re) r_sf : ℂ)
                else 0), abs_nonneg (ArithmeticFunction.moebius h : ℝ)]
    calc (∑ h ∈ g.divisors, _)
        ≤ ∑ _h ∈ g.divisors, (Δ.divisors.card : ℝ) ^ 2 := Finset.sum_le_sum hper_h
      _ = (g.divisors.card : ℝ) * (Δ.divisors.card : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Δ.divisors.card : ℝ) * (Δ.divisors.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right htau_g (sq_nonneg _)
      _ = (Δ.divisors.card : ℝ) ^ 3 := by ring
  nlinarith [norm_nonneg (∑ h ∈ g.divisors, (ArithmeticFunction.moebius h : ℂ) *
      ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
        ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
          ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
              r.divisors.card ≤ T_bad ∧ P_r h m' k r),
            if (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd then
              ((Real.exp (-(Real.log (((q_odd / (m' ^ 2 * r_sf) : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
              (jacobiSym (z₁'.re * z₂'.re) r_sf : ℂ)
            else 0), abs_nonneg (seamSpinFac g e z₁ z₂ : ℝ)]

/-! ### Section 2: Gauss Coordinates, `U_u` Cardinality, and `GoodSwapSum - MainSepSum` -/

lemma seamCoord_spec {p t₀ : ℕ} (hp : 1 ≤ p) {z : ℤ × ℤ} (hz : InCongLattice (p ^ 2) t₀ z) :
    let v₁ := (seamBasis p t₀ hp).1
    let v₂ := (seamBasis p t₀ hp).2
    let u := seamUCoord p t₀ hp z
    let v := seamVCoord p t₀ hp z
    z = (u * v₁.1 + v * v₂.1, u * v₁.2 + v * v₂.2) ∧
    u * ((p ^ 2 : ℕ) : ℤ) = z2Det z v₂ ∧
    v * ((p ^ 2 : ℕ) : ℤ) = z2Det v₁ z ∧
    u ^ 2 * ((p ^ 2 : ℕ) : ℤ) ^ 2 ≤ z2NormSq z * z2NormSq v₂ ∧
    v ^ 2 * ((p ^ 2 : ℕ) : ℤ) ^ 2 ≤ z2NormSq z * z2NormSq v₁ := by
  have hb := seamBasis_spec p t₀ hp
  obtain ⟨u, v, hrec, hu, hv, hu_le, hv_le⟩ := cramer_lattice_coords (by nlinarith : 1 ≤ p ^ 2) hb.1 hb.2.1 hb.2.2.1 hz
  have hp2_ne : (((p ^ 2 : ℕ) : ℤ)) ≠ 0 := by positivity
  have hu_eq : seamUCoord p t₀ hp z = u := by
    unfold seamUCoord; rw [← hu, Int.mul_ediv_cancel _ hp2_ne]
  have hv_eq : seamVCoord p t₀ hp z = v := by
    unfold seamVCoord; rw [← hv, Int.mul_ediv_cancel _ hp2_ne]
  rw [hu_eq, hv_eq]
  exact ⟨hrec, hu, hv, hu_le, hv_le⟩

lemma seamCoord_prim {p t₀ : ℕ} (hp : 1 ≤ p) {z : ℤ × ℤ} (hz : InCongLattice (p ^ 2) t₀ z)
    (hprim : Int.gcd z.1 z.2 = 1) :
    Int.gcd (seamUCoord p t₀ hp z) (seamVCoord p t₀ hp z) = 1 := by
  have hc := seamCoord_spec hp hz
  by_contra hne1
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
  have hqu : (q : ℤ) ∣ seamUCoord p t₀ hp z := Int.natCast_dvd.mpr (dvd_trans hqd (Nat.gcd_dvd_left _ _))
  have hqv : (q : ℤ) ∣ seamVCoord p t₀ hp z := Int.natCast_dvd.mpr (dvd_trans hqd (Nat.gcd_dvd_right _ _))
  have hq1 : (q : ℤ) ∣ z.1 := by
    rw [congr_arg Prod.fst hc.1]; exact dvd_add (dvd_mul_of_dvd_left hqu _) (dvd_mul_of_dvd_left hqv _)
  have hq2 : (q : ℤ) ∣ z.2 := by
    rw [congr_arg Prod.snd hc.1]; exact dvd_add (dvd_mul_of_dvd_left hqu _) (dvd_mul_of_dvd_left hqv _)
  have hqg : q ∣ Int.gcd z.1 z.2 := Nat.dvd_gcd (Int.natCast_dvd.mp hq1) (Int.natCast_dvd.mp hq2)
  rw [hprim] at hqg; exact hq.ne_one (Nat.dvd_one.mp hqg)

/-- Squarefree divisor gcd symmetry on primitive pairs:
if `Squarefree r_rest`, `gcd(p₁) = gcd(p₂) = 1`, and `r_rest ∣ z2Det p₁ p₂`, then
`gcd(r_rest, |p₁.1|) = gcd(r_rest, |p₂.1|)`. -/
lemma seam_sqf_gcd_u_eq {r_rest : ℕ} (hsqf : Squarefree r_rest) {p₁ p₂ : ℤ × ℤ}
    (hprim₁ : Int.gcd p₁.1 p₁.2 = 1) (hprim₂ : Int.gcd p₂.1 p₂.2 = 1)
    (hdvd : (r_rest : ℤ) ∣ z2Det p₁ p₂) :
    Nat.gcd r_rest p₁.1.natAbs = Nat.gcd r_rest p₂.1.natAbs := by
  have h1 : Squarefree (Nat.gcd r_rest p₁.1.natAbs) := hsqf.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
  have h2 : Squarefree (Nat.gcd r_rest p₂.1.natAbs) := hsqf.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
  have hne1 : Nat.gcd r_rest p₁.1.natAbs ≠ 0 := h1.ne_zero
  have hne2 : Nat.gcd r_rest p₂.1.natAbs ≠ 0 := h2.ne_zero
  have hprime_iff : ∀ q : ℕ, q.Prime → (q ∣ Nat.gcd r_rest p₁.1.natAbs ↔ q ∣ Nat.gcd r_rest p₂.1.natAbs) := by
    intro q hq
    have hdir : ∀ (a b : ℤ × ℤ), Int.gcd a.1 a.2 = 1 → (r_rest : ℤ) ∣ z2Det a b →
        q ∣ Nat.gcd r_rest a.1.natAbs → q ∣ Nat.gcd r_rest b.1.natAbs := by
      intro a b hprim hab hqa
      have hqr : q ∣ r_rest := hqa.trans (Nat.gcd_dvd_left _ _)
      have hqa1 : (q : ℤ) ∣ a.1 := Int.natCast_dvd.mpr (hqa.trans (Nat.gcd_dvd_right _ _))
      have hqdet : (q : ℤ) ∣ z2Det a b := (Int.natCast_dvd.mpr hqr).trans hab
      have hq_prod : (q : ℤ) ∣ a.2 * b.1 := by
        have hid : a.2 * b.1 = a.1 * b.2 - z2Det a b := by unfold z2Det; ring
        rw [hid]; exact dvd_sub (dvd_mul_of_dvd_left hqa1 _) hqdet
      have hq_nat : q ∣ a.2.natAbs * b.1.natAbs := by
        have := Int.natCast_dvd.mp hq_prod; simpa [Int.natAbs_mul] using this
      have hq_nb : q ∣ b.1.natAbs := by
        rcases hq.dvd_mul.mp hq_nat with hq2 | hqb
        · exfalso
          have hqg : q ∣ Int.gcd a.1 a.2 := Nat.dvd_gcd (hqa.trans (Nat.gcd_dvd_right _ _)) hq2
          rw [hprim] at hqg; exact hq.ne_one (Nat.dvd_one.mp hqg)
        · exact hqb
      exact Nat.dvd_gcd hqr hq_nb
    have hdvd_rev : (r_rest : ℤ) ∣ z2Det p₂ p₁ := by
      have hid : z2Det p₂ p₁ = -z2Det p₁ p₂ := by unfold z2Det; ring
      rw [hid]; exact dvd_neg.mpr hdvd
    exact ⟨hdir p₁ p₂ hprim₁ hdvd, hdir p₂ p₁ hprim₂ hdvd_rev⟩
  refine Nat.eq_of_factorization_eq hne1 hne2 (fun q => ?_)
  by_cases hq : q.Prime
  · have hle1 : (Nat.gcd r_rest p₁.1.natAbs).factorization q ≤ 1 := by
      by_contra hgt
      have hq2 : q ^ 2 ∣ Nat.gcd r_rest p₁.1.natAbs :=
        (Nat.Prime.pow_dvd_iff_le_factorization hq hne1).mpr (by omega)
      exact hq.not_isUnit (h1 q (by simpa [sq] using hq2))
    have hle2 : (Nat.gcd r_rest p₂.1.natAbs).factorization q ≤ 1 := by
      by_contra hgt
      have hq2 : q ^ 2 ∣ Nat.gcd r_rest p₂.1.natAbs :=
        (Nat.Prime.pow_dvd_iff_le_factorization hq hne2).mpr (by omega)
      exact hq.not_isUnit (h2 q (by simpa [sq] using hq2))
    have hiff : 1 ≤ (Nat.gcd r_rest p₁.1.natAbs).factorization q ↔
        1 ≤ (Nat.gcd r_rest p₂.1.natAbs).factorization q := by
      rw [← Nat.Prime.dvd_iff_one_le_factorization hq hne1, ← Nat.Prime.dvd_iff_one_le_factorization hq hne2]
      exact hprime_iff q hq
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

/-- Uniform `r₃ ∣ u` count in a good congruence slice `S ⊆ boxPrimOdd L ∩ Λ(p^2, t₀)`. -/
lemma card_good_t0_u_dvd_le {L p K_bad t₀ r₃ : ℕ} (hL : 1 ≤ L) (hp : 1 ≤ p) (hK : 2 ≤ K_bad)
    (hKp : 2 * K_bad ≤ p) (hKL : 3 * K_bad * p ≤ L) (hr₃ : 1 ≤ r₃)
    (hgood_t0 : ((p / K_bad : ℕ) : ℤ) ^ 2 ≤ z2NormSq (seamBasis p t₀ hp).1)
    {S : Finset (ℤ × ℤ)} (hS : S ⊆ (boxPrimOdd L).filter (fun z => InCongLattice (p ^ 2) t₀ z)) :
    ((S.filter (fun z => seamUCoord p t₀ hp z ≠ 0 ∧ (r₃ : ℤ) ∣ seamUCoord p t₀ hp z)).card : ℝ) ≤
      28 * (L : ℝ) ^ 2 / ((r₃ : ℝ) * ((p ^ 2 : ℕ) : ℝ)) := by
  have hb := seamBasis_spec p t₀ hp
  set v₁ := (seamBasis p t₀ hp).1
  set v₂ := (seamBasis p t₀ hp).2
  set U := Nat.floor (Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₂ : ℝ)) / ((p ^ 2 : ℕ) : ℝ))
  set V := Nat.floor (Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₁ : ℝ)) / ((p ^ 2 : ℕ) : ℝ))
  have hcard_inj : (S.filter (fun z => seamUCoord p t₀ hp z ≠ 0 ∧ (r₃ : ℤ) ∣ seamUCoord p t₀ hp z)).card ≤
      ((Finset.Icc (-(U : ℤ)) (U : ℤ)).filter (fun u => u ≠ 0 ∧ (r₃ : ℤ) ∣ u) ×ˢ
        Finset.Icc (-(V : ℤ)) (V : ℤ)).card := by
    refine Finset.card_le_card_of_injOn (fun z => (seamUCoord p t₀ hp z, seamVCoord p t₀ hp z)) ?_ ?_
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzS, hne, hdvd⟩
      rcases Finset.mem_filter.mp (hS hzS) with ⟨hzB, hzL⟩
      have hcoord := seamCoord_spec hp hzL
      have hzn : z2NormSq z ≤ 2 * (L : ℤ) ^ 2 := by
        have hpr := Finset.mem_product.mp (Finset.mem_filter.mp hzB).1
        have ha : |z.1| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hpr.1)
        have hb' : |z.2| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hpr.2)
        unfold z2NormSq; nlinarith [abs_le.mp ha, abs_le.mp hb']
      have hbound_coord : ∀ (c : ℤ) (Nsq : ℤ), 0 ≤ Nsq →
          c ^ 2 * ((p ^ 2 : ℕ) : ℤ) ^ 2 ≤ z2NormSq z * Nsq →
          c ∈ Finset.Icc (-(Nat.floor (Real.sqrt (2 * (L : ℝ) ^ 2 * (Nsq : ℝ)) / ((p ^ 2 : ℕ) : ℝ)) : ℤ))
              (Nat.floor (Real.sqrt (2 * (L : ℝ) ^ 2 * (Nsq : ℝ)) / ((p ^ 2 : ℕ) : ℝ)) : ℤ) := by
        intro c Nsq hN hc2
        have hleZ : c ^ 2 * ((p ^ 2 : ℕ) : ℤ) ^ 2 ≤ 2 * (L : ℤ) ^ 2 * Nsq :=
          hc2.trans (mul_le_mul_of_nonneg_right hzn hN)
        have hleR : ((c.natAbs : ℝ) * ((p ^ 2 : ℕ) : ℝ)) ^ 2 ≤ 2 * (L : ℝ) ^ 2 * (Nsq : ℝ) := by
          have h1 : ((c.natAbs : ℤ) ^ 2 * ((p ^ 2 : ℕ) : ℤ) ^ 2) ≤ 2 * (L : ℤ) ^ 2 * Nsq := by
            simpa [Int.natAbs_sq] using hleZ
          have h2 : ((c.natAbs : ℝ) ^ 2 * ((p ^ 2 : ℕ) : ℝ) ^ 2) ≤ 2 * (L : ℝ) ^ 2 * (Nsq : ℝ) := by
            have h1R := Int.cast_le (R := ℝ).mpr h1
            simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat] using h1R
          linarith [mul_pow (c.natAbs : ℝ) ((p ^ 2 : ℕ) : ℝ) 2]
        have hsq : (c.natAbs : ℝ) * ((p ^ 2 : ℕ) : ℝ) ≤ Real.sqrt (2 * (L : ℝ) ^ 2 * (Nsq : ℝ)) :=
          Real.le_sqrt_of_sq_le hleR
        have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by positivity
        have hdiv : (c.natAbs : ℝ) ≤ Real.sqrt (2 * (L : ℝ) ^ 2 * (Nsq : ℝ)) / ((p ^ 2 : ℕ) : ℝ) :=
          (le_div_iff₀ hp2_pos).mpr hsq
        have hfl : c.natAbs ≤ Nat.floor (Real.sqrt (2 * (L : ℝ) ^ 2 * (Nsq : ℝ)) / ((p ^ 2 : ℕ) : ℝ)) :=
          Nat.le_floor hdiv
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨hbound_coord _ _ (by linarith [hb.2.2.2.1, hb.2.2.2.2.1]) hcoord.2.2.2.1, hne, hdvd⟩,
        hbound_coord _ _ (by linarith [hb.2.2.2.1]) hcoord.2.2.2.2⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      have h1 := seamCoord_spec hp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp hz₁).1)).2
      have h2 := seamCoord_spec hp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp hz₂).1)).2
      dsimp only at heq
      rcases Prod.mk.inj heq with ⟨hu, hv⟩
      rw [h1.1, h2.1, hu, hv]
  have hbase := card_congLattice_box_u_dvd_le (L := L) (q := p ^ 2) (t₀ := t₀) (r₃ := r₃)
    (by nlinarith) hr₃ hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.2
  have hv2_le : Real.sqrt (z2NormSq v₂ : ℝ) ≤ 3 * (K_bad : ℝ) * (p : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hpK : (p : ℝ) / (2 * (K_bad : ℝ)) ≤ ((p / K_bad : ℕ) : ℝ) := by
      have hdm := Nat.div_add_mod p K_bad
      have hml := Nat.mod_lt p (by omega : 0 < K_bad)
      have hge1 : 1 ≤ p / K_bad := Nat.div_pos (by omega) (by omega)
      have h1R : (p : ℝ) ≤ 2 * ((p / K_bad : ℕ) : ℝ) * (K_bad : ℝ) := by exact_mod_cast (by nlinarith : p ≤ 2 * (p / K_bad) * K_bad)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (K_bad : ℝ))]; linarith
    have hv1_lb : ((p : ℝ) / (2 * (K_bad : ℝ))) ^ 2 ≤ (z2NormSq v₁ : ℝ) := by
      have h1 : (((p / K_bad : ℕ) : ℝ)) ^ 2 ≤ (z2NormSq v₁ : ℝ) := by
        have h1R := Int.cast_le (R := ℝ).mpr hgood_t0
        push_cast at h1R; exact h1R
      exact (pow_le_pow_left₀ (by positivity) hpK 2).trans h1
    have hprodR : 3 * (z2NormSq v₁ : ℝ) * (z2NormSq v₂ : ℝ) ≤ 4 * (p : ℝ) ^ 4 := by
      have h1 : 3 * (z2NormSq v₁ : ℝ) * (z2NormSq v₂ : ℝ) ≤ 4 * (((p ^ 2 : ℕ) : ℝ)) ^ 2 := by
        exact_mod_cast hb.2.2.2.2.2.2
      push_cast at h1; linarith
    have hv2_nn : 0 ≤ (z2NormSq v₂ : ℝ) := by exact_mod_cast (by linarith [hb.2.2.2.1, hb.2.2.2.2.1] : (0 : ℤ) ≤ z2NormSq v₂)
    have h3 : 3 * ((p : ℝ) / (2 * (K_bad : ℝ))) ^ 2 * (z2NormSq v₂ : ℝ) ≤ 4 * (p : ℝ) ^ 4 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv1_lb (by norm_num)) hv2_nn).trans hprodR
    have h4K2 : (0 : ℝ) < 4 * (K_bad : ℝ) ^ 2 := by positivity
    have hrew : 3 * ((p : ℝ) / (2 * (K_bad : ℝ))) ^ 2 * (z2NormSq v₂ : ℝ) =
        (3 * (p : ℝ) ^ 2 * (z2NormSq v₂ : ℝ)) / (4 * (K_bad : ℝ) ^ 2) := by ring
    rw [hrew, div_le_iff₀ h4K2] at h3
    have hp2_pos : (0 : ℝ) < 3 * (p : ℝ) ^ 2 := by positivity
    nlinarith
  have hKL_R : 3 * (K_bad : ℝ) * (p : ℝ) ≤ (L : ℝ) := by exact_mod_cast hKL
  have h4_le : 4 * (L : ℝ) * Real.sqrt (z2NormSq v₂ : ℝ) / ((r₃ : ℝ) * ((p ^ 2 : ℕ) : ℝ)) ≤
      12 * (L : ℝ) ^ 2 / ((r₃ : ℝ) * ((p ^ 2 : ℕ) : ℝ)) := by
    have hnum : 4 * (L : ℝ) * Real.sqrt (z2NormSq v₂ : ℝ) ≤ 12 * (L : ℝ) ^ 2 := by
      have := hv2_le.trans hKL_R; nlinarith [show (0 : ℝ) ≤ (L : ℝ) by positivity]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hleR : ((S.filter (fun z => seamUCoord p t₀ hp z ≠ 0 ∧ (r₃ : ℤ) ∣ seamUCoord p t₀ hp z)).card : ℝ) ≤
      16 * (L : ℝ) ^ 2 / ((r₃ : ℝ) * ((p ^ 2 : ℕ) : ℝ)) +
        4 * (L : ℝ) * Real.sqrt (z2NormSq v₂ : ℝ) / ((r₃ : ℝ) * ((p ^ 2 : ℕ) : ℝ)) :=
    (Nat.cast_le.mpr hcard_inj).trans hbase
  have hsum_eq : 16 * (L : ℝ) ^ 2 / ((r₃ : ℝ) * ((p ^ 2 : ℕ) : ℝ)) +
      12 * (L : ℝ) ^ 2 / ((r₃ : ℝ) * ((p ^ 2 : ℕ) : ℝ)) =
      28 * (L : ℝ) ^ 2 / ((r₃ : ℝ) * ((p ^ 2 : ℕ) : ℝ)) := by ring
  linarith

/-- On a good `t₀` slice `S`, the number of pairs `(z₁, z₂) ∈ S ×ˢ S` with `u₁ = 0 ∨ u₂ = 0 ∨ B_u < gcd(|u₁|, |u₂|)`
is bounded by `120 * L^2 / p^2 + 1600 * L^4 / (p^4 * B_u)`. -/
lemma card_good_t0_bad_u_pairs_le {L p K_bad B_u t₀ : ℕ} (hL : 1 ≤ L) (hp : 1 ≤ p)
    (hK : 2 ≤ K_bad) (hKp : 2 * K_bad ≤ p) (hKL : 3 * K_bad * p ≤ L) (hBu : 1 ≤ B_u)
    (hgood_t0 : ((p / K_bad : ℕ) : ℤ) ^ 2 ≤ z2NormSq (seamBasis p t₀ hp).1)
    {S : Finset (ℤ × ℤ)} (hS : S ⊆ (boxPrimOdd L).filter (fun z => InCongLattice (p ^ 2) t₀ z)) :
    (((S ×ˢ S).filter (fun z => seamUCoord p t₀ hp z.1 = 0 ∨ seamUCoord p t₀ hp z.2 = 0 ∨
        B_u < Nat.gcd (seamUCoord p t₀ hp z.1).natAbs (seamUCoord p t₀ hp z.2).natAbs)).card : ℝ) ≤
      120 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ) +
      1600 * (L : ℝ) ^ 4 / (((p ^ 2 : ℕ) : ℝ) ^ 2 * (B_u : ℝ)) := by
  have hb := seamBasis_spec p t₀ hp
  set S0 := S.filter (fun z => seamUCoord p t₀ hp z = 0)
  have hS0_card : S0.card ≤ 2 := by
    have hsub : S0.image (fun z => seamVCoord p t₀ hp z) ⊆ ({1, -1} : Finset ℤ) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨z, hz, rfl⟩
      rcases Finset.mem_filter.mp hz with ⟨hzS, hu0⟩
      rcases Finset.mem_filter.mp (hS hzS) with ⟨hzB, hzL⟩
      have hpr := seamCoord_prim hp hzL (Finset.mem_filter.mp hzB).2.1
      rw [hu0] at hpr
      have hv1 : (seamVCoord p t₀ hp z).natAbs = 1 := by simpa [Int.gcd] using hpr
      have : seamVCoord p t₀ hp z = 1 ∨ seamVCoord p t₀ hp z = -1 := by omega
      simp [this]
    have hinj : Set.InjOn (fun z => seamVCoord p t₀ hp z) (S0 : Set (ℤ × ℤ)) := by
      intro z₁ hz₁ z₂ hz₂ heq
      have h1 := seamCoord_spec hp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp hz₁).1)).2
      have h2 := seamCoord_spec hp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp hz₂).1)).2
      dsimp only at heq
      rw [h1.1, h2.1, (Finset.mem_filter.mp hz₁).2, (Finset.mem_filter.mp hz₂).2, heq]
    calc S0.card = (S0.image (fun z => seamVCoord p t₀ hp z)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ({1, -1} : Finset ℤ).card := Finset.card_le_card hsub
      _ ≤ 2 := by decide
  have hS_card' : (S.card : ℝ) ≤ 30 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ) := by
    have hsplit : S = S0 ∪ S.filter (fun z => seamUCoord p t₀ hp z ≠ 0 ∧ (1 : ℤ) ∣ seamUCoord p t₀ hp z) := by
      ext z; simp only [S0, Finset.mem_union, Finset.mem_filter, one_dvd, and_true]; tauto
    have hc : S.card ≤ S0.card + (S.filter (fun z => seamUCoord p t₀ hp z ≠ 0 ∧ (1 : ℤ) ∣ seamUCoord p t₀ hp z)).card := by
      conv_lhs => rw [hsplit]
      exact Finset.card_union_le _ _
    have h1 := card_good_t0_u_dvd_le (r₃ := 1) hL hp hK hKp hKL (le_refl 1) hgood_t0 hS
    simp only [Nat.cast_one, one_mul] at h1
    have h0 : (S0.card : ℝ) ≤ 2 := by exact_mod_cast hS0_card
    have hcR : (S.card : ℝ) ≤ (S0.card : ℝ) +
        ((S.filter (fun z => seamUCoord p t₀ hp z ≠ 0 ∧ (1 : ℤ) ∣ seamUCoord p t₀ hp z)).card : ℝ) := by exact_mod_cast hc
    have h2_le : (2 : ℝ) ≤ 2 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ))]
      have hpL : p ≤ L := by nlinarith
      have hp2L2 : p ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hpL 2
      have : ((p ^ 2 : ℕ) : ℝ) ≤ (L : ℝ) ^ 2 := by exact_mod_cast hp2L2
      linarith
    have hsum_eq : 2 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ) + 28 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ) =
        30 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ) := by ring
    linarith
  set M_u := 4 * K_bad * L + 2
  have hu_le_M : ∀ z ∈ S, (seamUCoord p t₀ hp z).natAbs ≤ M_u := by
    intro z hz
    rcases Finset.mem_filter.mp (hS hz) with ⟨hzB, hzL⟩
    have hc := seamCoord_spec hp hzL
    have hzn : z2NormSq z ≤ 2 * (L : ℤ) ^ 2 := by
      have hpr := Finset.mem_product.mp (Finset.mem_filter.mp hzB).1
      have ha : |z.1| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hpr.1)
      have hb' : |z.2| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hpr.2)
      unfold z2NormSq; nlinarith [abs_le.mp ha, abs_le.mp hb']
    have hv2_le : z2NormSq (seamBasis p t₀ hp).2 ≤ 4 * (p : ℤ) ^ 4 := by
      have h1 := hb.2.2.2.2.2.2
      have hv1 : 1 ≤ z2NormSq (seamBasis p t₀ hp).1 := hb.2.2.2.1
      have hv2_nn : 0 ≤ z2NormSq (seamBasis p t₀ hp).2 := by linarith [hb.2.2.2.1, hb.2.2.2.2.1]
      push_cast at h1; nlinarith
    have hu2 : (seamUCoord p t₀ hp z).natAbs ^ 2 ≤ 8 * L ^ 2 := by
      have h1 : (seamUCoord p t₀ hp z) ^ 2 * ((p ^ 2 : ℕ) : ℤ) ^ 2 ≤ 2 * (L : ℤ) ^ 2 * (4 * (p : ℤ) ^ 4) :=
        hc.2.2.2.1.trans (mul_le_mul hzn hv2_le (by linarith [hb.2.2.2.1, hb.2.2.2.2.1]) (by positivity))
      have hp4 : (0 : ℤ) < (p : ℤ) ^ 4 := by positivity
      have h2 : (seamUCoord p t₀ hp z) ^ 2 ≤ 8 * (L : ℤ) ^ 2 := by push_cast at h1; nlinarith
      have h3 : ((seamUCoord p t₀ hp z).natAbs : ℤ) ^ 2 ≤ 8 * (L : ℤ) ^ 2 := by simpa [Int.natAbs_sq] using h2
      exact_mod_cast h3
    by_contra hgt
    push_neg at hgt
    have hsq := Nat.pow_lt_pow_left hgt (by norm_num : 2 ≠ 0)
    have hM : 8 * L ^ 2 ≤ M_u ^ 2 := by
      dsimp only [M_u]
      have h1 : 8 * L ≤ 4 * K_bad * L + 2 := by nlinarith
      nlinarith
    omega
  set U_zero := (S0 ×ˢ S) ∪ (S ×ˢ S0)
  set U_gcd := (Finset.Icc (B_u + 1) M_u).biUnion (fun r₃ =>
    (S.filter (fun z => seamUCoord p t₀ hp z ≠ 0 ∧ (r₃ : ℤ) ∣ seamUCoord p t₀ hp z)) ×ˢ
    (S.filter (fun z => seamUCoord p t₀ hp z ≠ 0 ∧ (r₃ : ℤ) ∣ seamUCoord p t₀ hp z)))
  have hsub : (S ×ˢ S).filter (fun z => seamUCoord p t₀ hp z.1 = 0 ∨ seamUCoord p t₀ hp z.2 = 0 ∨
      B_u < Nat.gcd (seamUCoord p t₀ hp z.1).natAbs (seamUCoord p t₀ hp z.2).natAbs) ⊆ U_zero ∪ U_gcd := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hpr, hcond⟩
    rcases Finset.mem_product.mp hpr with ⟨hz1, hz2⟩
    by_cases h01 : seamUCoord p t₀ hp z.1 = 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hz1, h01⟩, hz2⟩))
    · by_cases h02 : seamUCoord p t₀ hp z.2 = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hz1, Finset.mem_filter.mpr ⟨hz2, h02⟩⟩))
      · have hgt : B_u < Nat.gcd (seamUCoord p t₀ hp z.1).natAbs (seamUCoord p t₀ hp z.2).natAbs := by tauto
        set r₃ := Nat.gcd (seamUCoord p t₀ hp z.1).natAbs (seamUCoord p t₀ hp z.2).natAbs
        have hr₃_le : r₃ ≤ M_u :=
          (Nat.le_of_dvd (Int.natAbs_pos.mpr h01) (Nat.gcd_dvd_left _ _)).trans (hu_le_M z.1 hz1)
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r₃, Finset.mem_Icc.mpr ⟨by omega, hr₃_le⟩,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hz1, h01, Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)⟩,
            Finset.mem_filter.mpr ⟨hz2, h02, Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)⟩⟩⟩)
  have hU0_card : (U_zero.card : ℝ) ≤ 120 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ) := by
    have hc : U_zero.card ≤ S0.card * S.card + S.card * S0.card :=
      (Finset.card_union_le _ _).trans (by rw [Finset.card_product, Finset.card_product])
    have hcR : (U_zero.card : ℝ) ≤ 2 * (S0.card : ℝ) * (S.card : ℝ) := by
      have : (U_zero.card : ℝ) ≤ (S0.card : ℝ) * (S.card : ℝ) + (S.card : ℝ) * (S0.card : ℝ) := by exact_mod_cast hc
      linarith
    have h0R : (S0.card : ℝ) ≤ 2 := by exact_mod_cast hS0_card
    calc (U_zero.card : ℝ) ≤ 2 * (S0.card : ℝ) * (S.card : ℝ) := hcR
      _ ≤ 2 * 2 * (30 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) := by nlinarith [show (0 : ℝ) ≤ (S.card : ℝ) by positivity]
      _ = 120 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ) := by ring
  have hUgcd_card : (U_gcd.card : ℝ) ≤ 1600 * (L : ℝ) ^ 4 / (((p ^ 2 : ℕ) : ℝ) ^ 2 * (B_u : ℝ)) := by
    have hc1 : U_gcd.card ≤ ∑ r₃ ∈ Finset.Icc (B_u + 1) M_u,
        (S.filter (fun z => seamUCoord p t₀ hp z ≠ 0 ∧ (r₃ : ℤ) ∣ seamUCoord p t₀ hp z)).card ^ 2 :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun r₃ _ => by rw [Finset.card_product, sq]))
    have hc1R : (U_gcd.card : ℝ) ≤ ∑ r₃ ∈ Finset.Icc (B_u + 1) M_u,
        ((S.filter (fun z => seamUCoord p t₀ hp z ≠ 0 ∧ (r₃ : ℤ) ∣ seamUCoord p t₀ hp z)).card : ℝ) ^ 2 := by
      exact_mod_cast hc1
    have hterm : ∀ r₃ ∈ Finset.Icc (B_u + 1) M_u,
        ((S.filter (fun z => seamUCoord p t₀ hp z ≠ 0 ∧ (r₃ : ℤ) ∣ seamUCoord p t₀ hp z)).card : ℝ) ^ 2 ≤
          (28 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (1 / ((r₃ : ℝ) ^ 2)) := by
      intro r₃ hr₃
      have h1 := card_good_t0_u_dvd_le (r₃ := r₃) hL hp hK hKp hKL (by have := (Finset.mem_Icc.mp hr₃).1; omega) hgood_t0 hS
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      have heq : (28 * (L : ℝ) ^ 2 / ((r₃ : ℝ) * ((p ^ 2 : ℕ) : ℝ))) ^ 2 =
          (28 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (1 / ((r₃ : ℝ) ^ 2)) := by ring
      rwa [heq] at h2
    have hinv : (∑ r₃ ∈ Finset.Icc (B_u + 1) M_u, (1 : ℝ) / ((r₃ : ℝ) ^ 2)) ≤ 2 / (B_u : ℝ) := by
      have htel : ∀ r₃ ∈ Finset.Icc (B_u + 1) M_u,
          (1 : ℝ) / ((r₃ : ℝ) ^ 2) ≤ (1 : ℝ) / ((r₃ - 1 : ℕ) : ℝ) - (1 : ℝ) / (r₃ : ℝ) := by
        intro r₃ hr₃
        have hr2 : 2 ≤ r₃ := by have := (Finset.mem_Icc.mp hr₃).1; omega
        rw [Nat.cast_sub (by omega : 1 ≤ r₃), Nat.cast_one]
        have hr_pos : (0 : ℝ) < (r₃ : ℝ) := by positivity
        have hr1_pos : (0 : ℝ) < (r₃ : ℝ) - 1 := by
          have h2R : (2 : ℝ) ≤ (r₃ : ℝ) := by exact_mod_cast hr2
          linarith
        rw [div_sub_div _ _ hr1_pos.ne' hr_pos.ne', div_le_div_iff₀ (sq_pos_of_pos hr_pos) (mul_pos hr1_pos hr_pos)]
        nlinarith
      calc (∑ r₃ ∈ Finset.Icc (B_u + 1) M_u, (1 : ℝ) / ((r₃ : ℝ) ^ 2))
          ≤ ∑ r₃ ∈ Finset.Icc (B_u + 1) M_u, ((1 : ℝ) / ((r₃ - 1 : ℕ) : ℝ) - (1 : ℝ) / (r₃ : ℝ)) :=
            Finset.sum_le_sum htel
        _ ≤ 1 / (B_u : ℝ) := by
            by_cases hle : B_u + 1 ≤ M_u
            · set k := M_u - B_u
              have hIcc : Finset.Icc (B_u + 1) M_u = (Finset.range k).image (fun i => B_u + 1 + i) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
                constructor
                · intro ⟨h1, h2⟩; exact ⟨x - (B_u + 1), by omega, by omega⟩
                · rintro ⟨i, hi, rfl⟩; omega
              rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega)]
              have hrew : (∑ i ∈ Finset.range k, ((1 : ℝ) / ((B_u + 1 + i - 1 : ℕ) : ℝ) - (1 : ℝ) / ((B_u + 1 + i : ℕ) : ℝ))) =
                  ∑ i ∈ Finset.range k, ((1 : ℝ) / ((B_u + i : ℕ) : ℝ) - (1 : ℝ) / ((B_u + (i + 1) : ℕ) : ℝ)) :=
                Finset.sum_congr rfl (fun i _ => by
                  have h1 : B_u + 1 + i - 1 = B_u + i := by omega
                  have h2 : B_u + 1 + i = B_u + (i + 1) := by omega
                  rw [h1, h2])
              rw [hrew, Finset.sum_range_sub' (fun i => (1 : ℝ) / ((B_u + i : ℕ) : ℝ)) k]
              simp only [Nat.add_zero]
              have : 0 ≤ (1 : ℝ) / ((B_u + k : ℕ) : ℝ) := by positivity
              linarith
            · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]; positivity
        _ ≤ 2 / (B_u : ℝ) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    calc (U_gcd.card : ℝ)
        ≤ ∑ r₃ ∈ Finset.Icc (B_u + 1) M_u, (28 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (1 / ((r₃ : ℝ) ^ 2)) :=
          hc1R.trans (Finset.sum_le_sum hterm)
      _ = (28 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * ∑ r₃ ∈ Finset.Icc (B_u + 1) M_u, (1 / ((r₃ : ℝ) ^ 2)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (28 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (2 / (B_u : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
      _ = 1568 * (L : ℝ) ^ 4 / (((p ^ 2 : ℕ) : ℝ) ^ 2 * (B_u : ℝ)) := by ring
      _ ≤ 1600 * (L : ℝ) ^ 4 / (((p ^ 2 : ℕ) : ℝ) ^ 2 * (B_u : ℝ)) := by gcongr; norm_num
  have htot : ((S ×ˢ S).filter (fun z => seamUCoord p t₀ hp z.1 = 0 ∨ seamUCoord p t₀ hp z.2 = 0 ∨
      B_u < Nat.gcd (seamUCoord p t₀ hp z.1).natAbs (seamUCoord p t₀ hp z.2).natAbs)).card ≤
      U_zero.card + U_gcd.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have htotR : (((S ×ˢ S).filter (fun z => seamUCoord p t₀ hp z.1 = 0 ∨ seamUCoord p t₀ hp z.2 = 0 ∨
      B_u < Nat.gcd (seamUCoord p t₀ hp z.1).natAbs (seamUCoord p t₀ hp z.2).natAbs)).card : ℝ) ≤
      (U_zero.card : ℝ) + (U_gcd.card : ℝ) := by exact_mod_cast htot
  linarith

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
