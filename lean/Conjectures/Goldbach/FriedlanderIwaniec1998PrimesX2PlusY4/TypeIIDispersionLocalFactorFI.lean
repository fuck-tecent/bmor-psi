import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionCleanDiagFI

/-!
# Type II Dispersion Local Factor Expansion and Pair-Set Tail Bounds (FI 1998)

Prepares the clean local-density expansion of `bonfMainS2 - bonfMainS0` on `OffPos`:
1. Exact Euler-product definitions `oddPrimesLe`, `bigOddPrimes`, `localF0`, `localF2`,
   `fullDensS0`, `fullDensS2`, and `bonfDensS0`, `bonfDensS2`.
2. Exact local evaluations:
   - `localS2Factor_eq_localS0Factor_of_not_dvd`: at every odd prime `p ∤ gCross z₁ z₂`,
     `localS2Factor P₀ S z₁ z₂ p = localS0Factor P₀ S z₁ z₂ p`.
   - `localS2Factor_gt_P0_of_exact_dvd`: for odd prime `p > P₀` with `p ∥ gCross z₁ z₂` and
     `¬ (p : ℤ) ∣ z₁.re`,
     `localS2Factor P₀ ∅ z₁ z₂ p = 1 + ((p - 1 : ℝ) / (p : ℝ)) * (jacobiSym (z₁.re * z₂.re) p : ℝ)`.
   - Uniform upper bounds `localS0Factor_le`, `localS2Factor_le`, and Bonferroni truncation
     error bounds `abs_bonfDensS0_sub_fullDensS0_le` and `abs_bonfDensS2_sub_fullDensS2_le`.
3. Uniform `archMain` upper bound (`archMain_le_sqrt_ratio`, with exact `4^k` cancellation!).
4. Pair-set tail bounds on `OffPos` for:
   - `BadSq` (`∃ p > P₀, p.Prime ∧ p^2 ∣ |Δ|`),
   - `BadRe` (`∃ p > P₀, p.Prime ∧ p ∣ Δ ∧ p ∣ z₁.re`),
   - `LargeTau` (`|Δ|.divisors.card > ⌊(log x)^25⌋₊`),
   - Bonferroni truncation error (`bonfDensS2 - fullDensS2` and `bonfDensS0 - fullDensS0`).
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: Euler-Product Definitions and Bonferroni Densities -/

/-- Odd prime divisors of `|gCross z₁ z₂|` strictly exceeding `P₀`. -/
def bigOddPrimes (P₀ : ℕ) (z₁ z₂ : GaussianInt) : Finset ℕ :=
  (gCross z₁ z₂).natAbs.primeFactors.filter (fun p => Odd p ∧ P₀ < p)

/-- Full (untruncated) single-prime `S₀` Euler factor at odd prime `p ≤ P₀`. -/
noncomputable def localF0 (P₀ : ℕ) (z₁ z₂ : GaussianInt) (p : ℕ) : ℝ :=
  localS0Factor P₀ ∅ z₁ z₂ p - localS0Factor P₀ {p} z₁ z₂ p

/-- Full (untruncated) single-prime `S₂` Euler factor at odd prime `p ≤ P₀`. -/
noncomputable def localF2 (P₀ : ℕ) (z₁ z₂ : GaussianInt) (p : ℕ) : ℝ :=
  localS2Factor P₀ ∅ z₁ z₂ p - localS2Factor P₀ {p} z₁ z₂ p

/-- Bonferroni-truncated odd-prime local density for `S₀` and `S₁`. -/
noncomputable def bonfDensS0 (P₀ r : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  ∑ S ∈ bonfSubsets P₀ r, (-1 : ℝ) ^ S.card * oddLocalDensityS0 P₀ S z₁ z₂

/-- Bonferroni-truncated odd-prime local density for `S₂`. -/
noncomputable def bonfDensS2 (P₀ r : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  ∑ S ∈ bonfSubsets P₀ r, (-1 : ℝ) ^ S.card * oddLocalDensityS2 P₀ S z₁ z₂

/-- Full (untruncated) odd-prime Euler product for `S₀` and `S₁`. -/
noncomputable def fullDensS0 (P₀ : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  ∏ p ∈ oddPrimesLe P₀, localF0 P₀ z₁ z₂ p

/-- Full (untruncated) odd-prime Euler product for `S₂`. -/
noncomputable def fullDensS2 (P₀ : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  (∏ p ∈ oddPrimesLe P₀, localF2 P₀ z₁ z₂ p) *
  (∏ p ∈ bigOddPrimes P₀ z₁ z₂, localS2Factor P₀ ∅ z₁ z₂ p)

lemma bonfMainS0_eq_archMain_mul (P₀ r k : ℕ) (δ_ang : ℝ) (M₀ M₁ : ℕ) (z₁ z₂ : GaussianInt) :
    bonfMainS0 P₀ r k δ_ang M₀ M₁ z₁ z₂ =
      archMain k δ_ang M₀ M₁ z₁ z₂ * bonfDensS0 P₀ r z₁ z₂ := by
  unfold bonfMainS0 subMainS0 bonfDensS0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by ring

lemma bonfMainS2_eq_archMain_mul (P₀ r k : ℕ) (δ_ang : ℝ) (M₀ M₁ : ℕ) (z₁ z₂ : GaussianInt) :
    bonfMainS2 P₀ r k δ_ang M₀ M₁ z₁ z₂ =
      archMain k δ_ang M₀ M₁ z₁ z₂ * bonfDensS2 P₀ r z₁ z₂ := by
  unfold bonfMainS2 subMainS2 bonfDensS2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by ring

lemma mem_oddPrimesLe_iff {P₀ p : ℕ} :
    p ∈ oddPrimesLe P₀ ↔ p.Prime ∧ Odd p ∧ p ≤ P₀ := by
  unfold oddPrimesLe
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h3, hle⟩, hpr⟩
    exact ⟨hpr, hpr.odd_of_ne_two (by omega), hle⟩
  · rintro ⟨hpr, hodd, hle⟩
    have h3 : 3 ≤ p := by
      have h2 := hpr.two_le
      rcases hodd with ⟨m, hm⟩; omega
    exact ⟨⟨h3, hle⟩, hpr⟩

lemma mem_bigOddPrimes_iff {P₀ p : ℕ} {z₁ z₂ : GaussianInt} :
    p ∈ bigOddPrimes P₀ z₁ z₂ ↔
      p.Prime ∧ Odd p ∧ P₀ < p ∧ p ∣ (gCross z₁ z₂).natAbs ∧ (gCross z₁ z₂).natAbs ≠ 0 := by
  unfold bigOddPrimes
  simp only [Finset.mem_filter, Nat.mem_primeFactors]
  tauto

/-! ### Section 2: Exact Local Evaluations and Uniform Bounds -/

lemma localS0Factor_nonneg (P₀ : ℕ) (S : Finset ℕ) (z₁ z₂ : GaussianInt) (p : ℕ) :
    0 ≤ localS0Factor P₀ S z₁ z₂ p := by
  unfold localS0Factor
  split_ifs <;> positivity

lemma localS2Factor_nonneg (P₀ : ℕ) (S : Finset ℕ) (z₁ z₂ : GaussianInt) (p : ℕ) :
    0 ≤ localS2Factor P₀ S z₁ z₂ p := by
  unfold localS2Factor
  split_ifs <;> positivity

lemma localS0Factor_mem_le (P₀ : ℕ) {S : Finset ℕ} (z₁ z₂ : GaussianInt) {p : ℕ} (hp : p ∈ S) :
    localS0Factor P₀ S z₁ z₂ p ≤ 1 / ((p : ℝ) ^ 2) := by
  unfold localS0Factor
  rw [if_pos hp]
  split_ifs
  · positivity
  · exact le_rfl

lemma localS0Factor_not_mem_le_one (P₀ : ℕ) {S : Finset ℕ} (z₁ z₂ : GaussianInt) {p : ℕ}
    (hp : p ∉ S) :
    localS0Factor P₀ S z₁ z₂ p ≤ 1 := by
  unfold localS0Factor
  rw [if_neg hp]
  split_ifs with hle hpos
  · letI : NeZero (p ^ 1) := ⟨by positivity⟩
    have hcard : ((Finset.univ.filter (fun w : ZMod (p ^ 1) × ZMod (p ^ 1) =>
        (¬ (p : ℤ) ∣ z₁.norm ∨ ¬ p ∣ (gMulModP p 1 w z₁).2.val) ∧
        (¬ (p : ℤ) ∣ z₂.norm ∨ ¬ p ∣ (gMulModP p 1 w z₂).2.val))).card : ℝ) ≤ (p : ℝ) ^ 2 := by
      have h1 := Finset.card_filter_le (Finset.univ : Finset (ZMod (p ^ 1) × ZMod (p ^ 1)))
        (fun w => (¬ (p : ℤ) ∣ z₁.norm ∨ ¬ p ∣ (gMulModP p 1 w z₁).2.val) ∧
                  (¬ (p : ℤ) ∣ z₂.norm ∨ ¬ p ∣ (gMulModP p 1 w z₂).2.val))
      have h2 : (Finset.univ : Finset (ZMod (p ^ 1) × ZMod (p ^ 1))).card = p ^ 2 := by
        simp [Fintype.card_prod, ZMod.card, pow_one, sq]
      rw [h2] at h1
      exact_mod_cast h1
    exact (div_le_one (by positivity : (0 : ℝ) < (p : ℝ) ^ 2)).mpr hcard
  · exact le_rfl
  · exact le_rfl

lemma localS0Factor_eq_one_of_not_mem_not_dvd {P₀ : ℕ} {S : Finset ℕ} {z₁ z₂ : GaussianInt}
    {p : ℕ} (hp_not : p ∉ S) (hz1 : ¬ (p : ℤ) ∣ z₁.norm) (hz2 : ¬ (p : ℤ) ∣ z₂.norm) :
    localS0Factor P₀ S z₁ z₂ p = 1 := by
  unfold localS0Factor
  rw [if_neg hp_not]
  split_ifs with hle hpos
  · letI : NeZero (p ^ 1) := ⟨by positivity⟩
    have hfilt : (Finset.univ.filter (fun w : ZMod (p ^ 1) × ZMod (p ^ 1) =>
        (¬ (p : ℤ) ∣ z₁.norm ∨ ¬ p ∣ (gMulModP p 1 w z₁).2.val) ∧
        (¬ (p : ℤ) ∣ z₂.norm ∨ ¬ p ∣ (gMulModP p 1 w z₂).2.val))) = Finset.univ := by
      ext w; simp [hz1, hz2]
    rw [hfilt]
    have hcard : (Finset.univ : Finset (ZMod (p ^ 1) × ZMod (p ^ 1))).card = p ^ 2 := by
      simp [Fintype.card_prod, ZMod.card, pow_one, sq]
    rw [hcard, Nat.cast_pow, div_self (by positivity : ((p : ℝ) ^ 2) ≠ 0)]
  · rfl
  · rfl

lemma localS0Factor_congr_mem {P₀ : ℕ} {S₁ S₂ : Finset ℕ} {z₁ z₂ : GaussianInt} {p : ℕ}
    (hiff : p ∈ S₁ ↔ p ∈ S₂) :
    localS0Factor P₀ S₁ z₁ z₂ p = localS0Factor P₀ S₂ z₁ z₂ p := by
  unfold localS0Factor
  by_cases h : p ∈ S₁
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (mt hiff.mpr h)]

lemma localS2Factor_congr_mem {P₀ : ℕ} {S₁ S₂ : Finset ℕ} {z₁ z₂ : GaussianInt} {p : ℕ}
    (hiff : p ∈ S₁ ↔ p ∈ S₂) :
    localS2Factor P₀ S₁ z₁ z₂ p = localS2Factor P₀ S₂ z₁ z₂ p := by
  unfold localS2Factor
  by_cases h : p ∈ S₁
  · simp only [if_pos h, if_pos (hiff.mp h)]
  · simp only [if_neg h, if_neg (mt hiff.mpr h)]

/-- When `p ∤ gCross z₁ z₂` (`e = 0`) and `p` is prime (with `p ∈ S → p ≤ P₀`),
`localS2Factor = localS0Factor` identically. -/
theorem localS2Factor_eq_localS0Factor_of_not_dvd {P₀ : ℕ} (S : Finset ℕ)
    {z₁ z₂ : GaussianInt} {p : ℕ} (hp : p.Prime) (hpS_le : p ∈ S → p ≤ P₀)
    (hndvd : ¬ (p : ℤ) ∣ gCross z₁ z₂) :
    localS2Factor P₀ S z₁ z₂ p = localS0Factor P₀ S z₁ z₂ p := by
  have hp_pos : 0 < p := hp.pos
  have : Fact p.Prime := ⟨hp⟩
  have hndvd_nat : ¬ p ∣ (gCross z₁ z₂).natAbs := by
    intro h; exact hndvd (Int.natCast_dvd.mpr h)
  have he0 : padicValNat p (gCross z₁ z₂).natAbs = 0 := by
    rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd hndvd_nat
  unfold localS2Factor localS0Factor
  rw [dif_pos hp_pos]
  dsimp only
  conv_lhs => rw [he0, zero_add, pow_one, zero_add]
  have hdet_ne : ((gCross z₁ z₂ : ℤ) : ZMod p) ≠ 0 := by
    intro h0; exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
  by_cases hpS : p ∈ S
  · rw [if_pos hpS, if_pos hpS, pow_one]
    -- `p ∣ (b₁^2 z₂ - b₂^2 z₁)` with `p ∤ gCross` implies `b₁ = 0 ∧ b₂ = 0` in `range p`.
    have hzero_iff : ∀ bb ∈ Finset.range p ×ˢ Finset.range p,
        ((p : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
         (p : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im)) ↔ bb = (0, 0) := by
      intro bb hbb
      rcases Finset.mem_product.mp hbb with ⟨hb1, hb2⟩
      have hb1_lt : bb.1 < p := Finset.mem_range.mp hb1
      have hb2_lt : bb.2 < p := Finset.mem_range.mp hb2
      constructor
      · rintro ⟨hre, him⟩
        have h1 : (p : ℤ) ∣ (bb.1 : ℤ) ^ 2 * gCross z₁ z₂ := by
          have hid : (bb.1 : ℤ) ^ 2 * gCross z₁ z₂ =
              z₁.re * ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im) -
              z₁.im * ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) := by
            unfold gCross; ring
          rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right him _) (dvd_mul_of_dvd_right hre _)
        have h2 : (p : ℤ) ∣ (bb.2 : ℤ) ^ 2 * gCross z₁ z₂ := by
          have hid : (bb.2 : ℤ) ^ 2 * gCross z₁ z₂ =
              z₂.re * ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im) -
              z₂.im * ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) := by
            unfold gCross; ring
          rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right him _) (dvd_mul_of_dvd_right hre _)
        have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have hd1 : (p : ℤ) ∣ (bb.1 : ℤ) := hpZ.dvd_of_dvd_pow ((hpZ.dvd_or_dvd h1).resolve_right hndvd)
        have hd2 : (p : ℤ) ∣ (bb.2 : ℤ) := hpZ.dvd_of_dvd_pow ((hpZ.dvd_or_dvd h2).resolve_right hndvd)
        have hd1N : p ∣ bb.1 := Int.natCast_dvd_natCast.mp hd1
        have hd2N : p ∣ bb.2 := Int.natCast_dvd_natCast.mp hd2
        have h01 : bb.1 = 0 := Nat.eq_zero_of_dvd_of_lt hd1N hb1_lt
        have h02 : bb.2 = 0 := Nat.eq_zero_of_dvd_of_lt hd2N hb2_lt
        exact Prod.ext h01 h02
      · rintro rfl; simp
    by_cases hzn : (p : ℤ) ∣ z₁.norm ∨ (p : ℤ) ∣ z₂.norm
    · rw [if_pos hzn]
      have hle : p ≤ P₀ := hpS_le hpS
      have hempty : ((Finset.range p ×ˢ Finset.range p).filter (fun bb =>
          (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ ¬ p ∣ bb.1) ∧
          (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm) ∨ ¬ p ∣ bb.2) ∧
          (p : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
          (p : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im))) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro bb hbb ⟨hc1, hc2, hre, him⟩
        have h0 := (hzero_iff bb hbb).mp ⟨hre, him⟩
        rw [h0] at hc1 hc2
        rcases hzn with h1 | h2
        · exact hc1.elim (fun h => h ⟨hle, h1⟩) (fun h => h (dvd_zero p))
        · exact hc2.elim (fun h => h ⟨hle, h2⟩) (fun h => h (dvd_zero p))
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    · rw [if_neg hzn]
      have hsing : ((Finset.range p ×ˢ Finset.range p).filter (fun bb =>
          (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ ¬ p ∣ bb.1) ∧
          (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm) ∨ ¬ p ∣ bb.2) ∧
          (p : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
          (p : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im))) = {(0, 0)} := by
        ext bb
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hbb, _, _, hre, him⟩; exact (hzero_iff bb hbb).mp ⟨hre, him⟩
        · rintro rfl
          push Not at hzn
          refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp_pos, Finset.mem_range.mpr hp_pos⟩,
            Or.inl (fun h => hzn.1 h.2), Or.inl (fun h => hzn.2 h.2), by simp, by simp⟩
      rw [hsing, Finset.card_singleton, Nat.cast_one]
  · rw [if_neg hpS, if_neg hpS, pow_zero]
    simp only [Nat.cast_one, one_dvd, and_true]
    by_cases hle : p ≤ P₀
    · rw [if_pos hle, dif_pos hp_pos]
      letI : NeZero (p ^ 1) := ⟨by positivity⟩
      -- Map `w ↦ ((w * z₁).im, (w * z₂).im)` is a bijection `(ZMod p)^2 ≃ (ZMod p)^2` since `p ∤ gCross`.
      have hcard_eq :
          ((Finset.range p ×ˢ Finset.range p).filter (fun bb =>
            (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ ¬ p ∣ bb.1) ∧
            (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm) ∨ ¬ p ∣ bb.2))).card =
          (Finset.univ.filter (fun w : ZMod (p ^ 1) × ZMod (p ^ 1) =>
            (¬ (p : ℤ) ∣ z₁.norm ∨ ¬ p ∣ (gMulModP p 1 w z₁).2.val) ∧
            (¬ (p : ℤ) ∣ z₂.norm ∨ ¬ p ∣ (gMulModP p 1 w z₂).2.val))).card := by
        symm
        refine Finset.card_bij
          (fun (w : ZMod (p ^ 1) × ZMod (p ^ 1)) _ =>
            ((gMulModP p 1 w z₁).2.val, (gMulModP p 1 w z₂).2.val))
          ?_ ?_ ?_
        · intro w hw
          rcases Finset.mem_filter.mp hw with ⟨_, h1, h2⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_, ?_⟩
          · exact Finset.mem_range.mpr (by simpa [pow_one] using ZMod.val_lt (gMulModP p 1 w z₁).2)
          · exact Finset.mem_range.mpr (by simpa [pow_one] using ZMod.val_lt (gMulModP p 1 w z₂).2)
          · rcases h1 with h | h; exact Or.inl (fun ha => h ha.2); exact Or.inr h
          · rcases h2 with h | h; exact Or.inl (fun ha => h ha.2); exact Or.inr h
        · intro w₁ _ w₂ _ heq
          have he1 : (gMulModP p 1 w₁ z₁).2 = (gMulModP p 1 w₂ z₁).2 :=
            ZMod.val_injective _ (congrArg Prod.fst heq)
          have he2 : (gMulModP p 1 w₁ z₂).2 = (gMulModP p 1 w₂ z₂).2 :=
            ZMod.val_injective _ (congrArg Prod.snd heq)
          -- Cast to `ZMod p` via `pow_one`
          have hp1 : p ^ 1 = p := pow_one p
          have hlin1 : (w₁.1 - w₂.1) * (z₁.im : ZMod (p ^ 1)) + (w₁.2 - w₂.2) * (z₁.re : ZMod (p ^ 1)) = 0 := by
            unfold gMulModP at he1; dsimp only at he1; linear_combination he1
          have hlin2 : (w₁.1 - w₂.1) * (z₂.im : ZMod (p ^ 1)) + (w₁.2 - w₂.2) * (z₂.re : ZMod (p ^ 1)) = 0 := by
            unfold gMulModP at he2; dsimp only at he2; linear_combination he2
          have hdet1 : ((gCross z₁ z₂ : ℤ) : ZMod (p ^ 1)) ≠ 0 := by
            intro h0
            exact hndvd (by simpa [pow_one] using (ZMod.intCast_zmod_eq_zero_iff_dvd (gCross z₁ z₂) (p ^ 1)).mp h0)
          have hmul1 : ((gCross z₁ z₂ : ℤ) : ZMod (p ^ 1)) * (w₁.1 - w₂.1) = 0 := by
            unfold gCross; push_cast
            linear_combination (z₁.re : ZMod (p ^ 1)) * hlin2 - (z₂.re : ZMod (p ^ 1)) * hlin1
          have hmul2 : ((gCross z₁ z₂ : ℤ) : ZMod (p ^ 1)) * (w₁.2 - w₂.2) = 0 := by
            unfold gCross; push_cast
            linear_combination (z₂.im : ZMod (p ^ 1)) * hlin1 - (z₁.im : ZMod (p ^ 1)) * hlin2
          -- Since `p ^ 1 = p` is prime, `ZMod (p ^ 1)` is a field / domain!
          have hdom : ∀ x : ZMod (p ^ 1), ((gCross z₁ z₂ : ℤ) : ZMod (p ^ 1)) * x = 0 → x = 0 := by
            intro x hx
            have hcast : ∀ y : ZMod (p ^ 1), (ZMod.castHom (dvd_of_eq (pow_one p).symm) (ZMod p) y = 0) → y = 0 := by
              intro y hy
              have hval : y.val = 0 := by
                have hlt : y.val < p := by simpa [pow_one] using ZMod.val_lt y
                have hd : p ∣ y.val := by
                  have := (ZMod.natCast_eq_zero_iff y.val p).mp (by simpa [ZMod.castHom_apply] using hy)
                  exact this
                exact Nat.eq_zero_of_dvd_of_lt hd hlt
              exact ZMod.val_injective _ (by simpa using hval)
            apply hcast
            have hm := congrArg (ZMod.castHom (dvd_of_eq (pow_one p).symm) (ZMod p)) hx
            rw [map_mul, map_zero, map_intCast] at hm
            exact (mul_eq_zero.mp hm).resolve_left hdet_ne
          have h10 := sub_eq_zero.mp (hdom _ hmul1)
          have h20 := sub_eq_zero.mp (hdom _ hmul2)
          exact Prod.ext h10 h20
        · intro bb hbb
          rcases Finset.mem_filter.mp hbb with ⟨hpr, hc1, hc2⟩
          rcases Finset.mem_product.mp hpr with ⟨hb1, hb2⟩
          have hb1_lt : bb.1 < p := Finset.mem_range.mp hb1
          have hb2_lt : bb.2 < p := Finset.mem_range.mp hb2
          set invD : ZMod p := ((gCross z₁ z₂ : ℤ) : ZMod p)⁻¹
          set u1p : ZMod p := invD * ((z₁.re : ZMod p) * (bb.2 : ZMod p) - (z₂.re : ZMod p) * (bb.1 : ZMod p))
          set u2p : ZMod p := invD * ((z₂.im : ZMod p) * (bb.1 : ZMod p) - (z₁.im : ZMod p) * (bb.2 : ZMod p))
          set w : ZMod (p ^ 1) × ZMod (p ^ 1) := ((u1p.val : ZMod (p ^ 1)), (u2p.val : ZMod (p ^ 1)))
          have him_eq : (gMulModP p 1 w z₁).2.val = bb.1 ∧ (gMulModP p 1 w z₂).2.val = bb.2 := by
            have hcast1 : ZMod.castHom (dvd_of_eq (pow_one p).symm) (ZMod p) (gMulModP p 1 w z₁).2 = (bb.1 : ZMod p) := by
              unfold gMulModP; dsimp only [w]
              simp only [map_add, map_mul, map_natCast, map_intCast, ZMod.natCast_zmod_val]
              dsimp only [u1p, u2p]
              have hmul : invD * ((gCross z₁ z₂ : ℤ) : ZMod p) = 1 := inv_mul_cancel₀ hdet_ne
              have hid : invD * ((z₁.re : ZMod p) * (bb.2 : ZMod p) - (z₂.re : ZMod p) * (bb.1 : ZMod p)) * (z₁.im : ZMod p) +
                  invD * ((z₂.im : ZMod p) * (bb.1 : ZMod p) - (z₁.im : ZMod p) * (bb.2 : ZMod p)) * (z₁.re : ZMod p) =
                  (invD * ((gCross z₁ z₂ : ℤ) : ZMod p)) * (bb.1 : ZMod p) := by
                unfold gCross; push_cast; ring
              rw [hid, hmul, one_mul]
            have hcast2 : ZMod.castHom (dvd_of_eq (pow_one p).symm) (ZMod p) (gMulModP p 1 w z₂).2 = (bb.2 : ZMod p) := by
              unfold gMulModP; dsimp only [w]
              simp only [map_add, map_mul, map_natCast, map_intCast, ZMod.natCast_zmod_val]
              dsimp only [u1p, u2p]
              have hmul : invD * ((gCross z₁ z₂ : ℤ) : ZMod p) = 1 := inv_mul_cancel₀ hdet_ne
              have hid : invD * ((z₁.re : ZMod p) * (bb.2 : ZMod p) - (z₂.re : ZMod p) * (bb.1 : ZMod p)) * (z₂.im : ZMod p) +
                  invD * ((z₂.im : ZMod p) * (bb.1 : ZMod p) - (z₁.im : ZMod p) * (bb.2 : ZMod p)) * (z₂.re : ZMod p) =
                  (invD * ((gCross z₁ z₂ : ℤ) : ZMod p)) * (bb.2 : ZMod p) := by
                unfold gCross; push_cast; ring
              rw [hid, hmul, one_mul]
            have hval_eq : ∀ (x : ZMod (p ^ 1)) (b : ℕ), b < p →
                ZMod.castHom (dvd_of_eq (pow_one p).symm) (ZMod p) x = (b : ZMod p) → x.val = b := by
              intro x b hb hcx
              have hx_lt : x.val < p := by simpa [pow_one] using ZMod.val_lt x
              have hmod : (x.val : ZMod p) = (b : ZMod p) := by
                simpa [ZMod.castHom_apply] using hcx
              have h1 := congrArg ZMod.val hmod
              rw [ZMod.val_natCast_of_lt hx_lt, ZMod.val_natCast_of_lt hb] at h1
              exact h1
            exact ⟨hval_eq _ bb.1 hb1_lt hcast1, hval_eq _ bb.2 hb2_lt hcast2⟩
          refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Prod.ext him_eq.1 him_eq.2⟩
          · rw [him_eq.1]; rcases hc1 with h | h; exact Or.inl (fun hz => h ⟨hle, hz⟩); exact Or.inr h
          · rw [him_eq.2]; rcases hc2 with h | h; exact Or.inl (fun hz => h ⟨hle, hz⟩); exact Or.inr h
      rw [hcard_eq]
    · rw [if_neg hle]
      have hfilt : ((Finset.range p ×ˢ Finset.range p).filter (fun bb =>
          (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ ¬ p ∣ bb.1) ∧
          (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm) ∨ ¬ p ∣ bb.2))) = Finset.range p ×ˢ Finset.range p := by
        ext bb; simp [hle]
      rw [hfilt, Finset.card_product, Finset.card_range, Nat.cast_mul, ← sq,
          div_self (by positivity : ((p : ℝ) ^ 2) ≠ 0)]

/-! ### Section 2b: Exact `p > P₀`, `p ∥ Δ` Evaluation and Universal Prime-Power Upper Bounds -/

/-- Exact evaluation of `localS2Factor P₀ ∅ z₁ z₂ p` when `p > P₀` is an odd prime with
`padicValNat p |gCross z₁ z₂| = 1`, primitive `z₁, z₂`, and `¬ (p : ℤ) ∣ z₁.re`:
`localS2Factor P₀ ∅ z₁ z₂ p = 1 + ((p - 1 : ℝ) / (p : ℝ)) * (jacobiSym (z₁.re * z₂.re) p : ℝ)`. -/
theorem localS2Factor_gt_P0_of_exact_dvd {P₀ p : ℕ} {z₁ z₂ : GaussianInt}
    (hp : p.Prime) (hodd : Odd p) (hgt : P₀ < p)
    (hz₁ : IsPrimitive z₁) (hz₂ : IsPrimitive z₂)
    (he1 : padicValNat p (gCross z₁ z₂).natAbs = 1)
    (hre1 : ¬ (p : ℤ) ∣ z₁.re) :
    localS2Factor P₀ ∅ z₁ z₂ p =
      1 + (((p : ℝ) - 1) / (p : ℝ)) * (jacobiSym (z₁.re * z₂.re) p : ℝ) := by
  have hp_pos : 0 < p := hp.pos
  have : Fact p.Prime := ⟨hp⟩
  have hcross_ne : gCross z₁ z₂ ≠ 0 := by
    intro h0
    rw [Nat.padicValNat_def, h0, Int.natAbs_zero, multiplicity_zero] at he1
    omega
  have hp_dvd_nat : p ∣ (gCross z₁ z₂).natAbs := by
    by_contra hnd
    have h0 : padicValNat p (gCross z₁ z₂).natAbs = 0 := by
      rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd hnd
    omega
  have hp_dvd : (p : ℤ) ∣ gCross z₁ z₂ := Int.natCast_dvd.mpr hp_dvd_nat
  have hz1p : ¬ ((p : ℤ) ∣ z₁.re ∧ (p : ℤ) ∣ z₁.im) := fun h => hre1 h.1
  have hz2p : ¬ ((p : ℤ) ∣ z₂.re ∧ (p : ℤ) ∣ z₂.im) := by
    rintro ⟨h1, h2⟩
    have hgd : p ∣ Int.gcd z₂.re z₂.im :=
      Nat.dvd_gcd (Int.natCast_dvd.mp h1) (Int.natCast_dvd.mp h2)
    rw [hz₂] at hgd; exact hp.not_dvd_one hgd
  obtain ⟨lam, hlam_re, hlam_im⟩ := exists_ratio_mod_p_of_dvd_gCross hp hz1p hz2p hp_dvd
  have hj_eq : jacobiSym ((lam : ZMod p).val : ℤ) p = jacobiSym (z₁.re * z₂.re) p :=
    jacobiSym_ratio_eq_re hp hlam_re hre1
  unfold localS2Factor
  rw [dif_pos hp_pos]
  dsimp only
  rw [he1, if_neg (Finset.notMem_empty p), add_zero, pow_one]
  -- Simplify guards since `¬ p ≤ P₀`
  have hnle : ¬ p ≤ P₀ := by omega
  have hfilt_eq' : ((Finset.range (p ^ (1 + 1)) ×ˢ Finset.range (p ^ (1 + 1))).filter (fun bb =>
      (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ ¬ p ∣ bb.1) ∧
      (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm) ∨ ¬ p ∣ bb.2) ∧
      (p : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
      (p : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im))) =
      (Finset.range (p ^ 2) ×ˢ Finset.range (p ^ 2)).filter (fun bb =>
        ((bb.2 : ZMod p) ^ 2 = (lam : ZMod p) * (bb.1 : ZMod p) ^ 2)) := by
    ext bb
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, hnle, false_and,
      not_false_eq_true, true_or, true_and]
    refine and_congr_right fun _ => ?_
    have hz1_re_ne : (z₁.re : ZMod p) ≠ 0 := by
      intro h0; exact hre1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hlam_re, hlam_im]
    constructor
    · rintro ⟨h1, _⟩
      have hfac : ((lam : ZMod p) * (bb.1 : ZMod p) ^ 2 - (bb.2 : ZMod p) ^ 2) * (z₁.re : ZMod p) = 0 := by
        linear_combination h1
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hz1_re_ne)).symm
    · intro heq
      exact ⟨by linear_combination -(z₁.re : ZMod p) * heq, by linear_combination -(z₁.im : ZMod p) * heq⟩
  rw [hfilt_eq']
  -- Lift count from `ZMod p × ZMod p` to `(range (p^2))^2` (factor `p^2`)
  set Smod := (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun x => x.2 ^ 2 = (lam : ZMod p) * x.1 ^ 2)
  have hlift : ((Finset.range (p ^ 2) ×ˢ Finset.range (p ^ 2)).filter (fun bb =>
      (bb.2 : ZMod p) ^ 2 = (lam : ZMod p) * (bb.1 : ZMod p) ^ 2)).card = p ^ 2 * Smod.card := by
    have hbij : ((Finset.range (p ^ 2) ×ˢ Finset.range (p ^ 2)).filter (fun bb =>
        (bb.2 : ZMod p) ^ 2 = (lam : ZMod p) * (bb.1 : ZMod p) ^ 2)).card =
        ((Finset.range p ×ˢ Finset.range p) ×ˢ Smod).card := by
      refine Finset.card_bij
        (fun bb _ => ((bb.1 / p, bb.2 / p), ((bb.1 : ZMod p), (bb.2 : ZMod p)))) ?_ ?_ ?_
      · intro bb hbb
        rcases Finset.mem_filter.mp hbb with ⟨hpr, hsq⟩
        rcases Finset.mem_product.mp hpr with ⟨hb1, hb2⟩
        have hb1_lt : bb.1 < p * p := by simpa [sq] using Finset.mem_range.mp hb1
        have hb2_lt : bb.2 < p * p := by simpa [sq] using Finset.mem_range.mp hb2
        refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hb1_lt),
           Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hb2_lt)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq⟩⟩
      · intro b₁ _ b₂ _ heq
        have hq1 : b₁.1 / p = b₂.1 / p := congrArg (fun x => x.1.1) heq
        have hq2 : b₁.2 / p = b₂.2 / p := congrArg (fun x => x.1.2) heq
        have hr1 : b₁.1 % p = b₂.1 % p := by
          have h := congrArg (fun x => x.2.1.val) heq
          simpa [ZMod.val_natCast] using h
        have hr2 : b₁.2 % p = b₂.2 % p := by
          have h := congrArg (fun x => x.2.2.val) heq
          simpa [ZMod.val_natCast] using h
        exact Prod.ext
          (by rw [← Nat.div_add_mod b₁.1 p, ← Nat.div_add_mod b₂.1 p, hq1, hr1])
          (by rw [← Nat.div_add_mod b₁.2 p, ← Nat.div_add_mod b₂.2 p, hq2, hr2])
      · rintro ⟨⟨q1, q2⟩, ⟨r1, r2⟩⟩ hmem
        rcases Finset.mem_product.mp hmem with ⟨hq, hr⟩
        rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
        rcases Finset.mem_filter.mp hr with ⟨_, hsq⟩
        have hq1_lt : q1 < p := Finset.mem_range.mp hq1
        have hq2_lt : q2 < p := Finset.mem_range.mp hq2
        have hr1_lt : r1.val < p := ZMod.val_lt r1
        have hr2_lt : r2.val < p := ZMod.val_lt r2
        refine ⟨(p * q1 + r1.val, p * q2 + r2.val), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩, ?_⟩
          · rw [sq]; nlinarith
          · rw [sq]; nlinarith
          · simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
            exact hsq
        · have hd1 : (p * q1 + r1.val) / p = q1 := by
            rw [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hr1_lt, add_zero]
          have hd2 : (p * q2 + r2.val) / p = q2 := by
            rw [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hr2_lt, add_zero]
          refine Prod.ext (Prod.ext hd1 hd2) (Prod.ext ?_ ?_)
          · simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
          · simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
    rw [hbij, Finset.card_product, Finset.card_product, Finset.card_range, ← sq]
  -- Count `Smod`: `(0, 0)` plus `(p - 1)` values of `x₁ ≠ 0` each with `1 + (lam / p)` roots `x₂`
  have hSmod_card : (Smod.card : ℝ) = (p : ℝ) + ((p : ℝ) - 1) * (jacobiSym ((lam : ZMod p).val : ℤ) p : ℝ) := by
    have hsplit : Smod = (Smod.filter (fun x => x.1 = 0)) ∪ (Smod.filter (fun x => x.1 ≠ 0)) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint (Smod.filter (fun x => x.1 = 0)) (Smod.filter (fun x => x.1 ≠ 0)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hzero : Smod.filter (fun x => x.1 = 0) = {(0, 0)} := by
      ext x; simp only [Smod, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hsq, hx1⟩
        rw [hx1, zero_pow (by norm_num), mul_zero, sq_eq_zero_iff] at hsq
        exact Prod.ext hx1 hsq
      · rintro rfl; simp
    have hnz : (Smod.filter (fun x => x.1 ≠ 0)).card =
        (p - 1) * ((Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = (lam : ZMod p))).card := by
      have hbij : (Smod.filter (fun x => x.1 ≠ 0)).card =
          (((Finset.univ : Finset (ZMod p)).filter (fun x1 => x1 ≠ 0)) ×ˢ
           ((Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = (lam : ZMod p)))).card := by
        refine Finset.card_bij (fun x _ => (x.1, x.2 * x.1⁻¹)) ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxS, hx1⟩
          have hsq : x.2 ^ 2 = (lam : ZMod p) * x.1 ^ 2 := (Finset.mem_filter.mp hxS).2
          refine Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          rw [mul_pow, hsq, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx1, one_pow, mul_one]
        · intro a ha b hb heq
          have ha1 : a.1 ≠ 0 := (Finset.mem_filter.mp ha).2
          rcases Prod.mk.inj heq with ⟨h1, h2⟩
          rw [← h1] at h2
          exact Prod.ext h1 (mul_right_cancel₀ (inv_ne_zero ha1) h2)
        · rintro ⟨x1, y⟩ hxy
          rcases Finset.mem_product.mp hxy with ⟨hx1, hy⟩
          have hx1_ne : x1 ≠ 0 := (Finset.mem_filter.mp hx1).2
          have hy_sq : y ^ 2 = (lam : ZMod p) := (Finset.mem_filter.mp hy).2
          refine ⟨(x1, y * x1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hx1_ne⟩, ?_⟩
          · rw [mul_pow, hy_sq]
          · exact Prod.ext rfl (by rw [mul_assoc, mul_inv_cancel₀ hx1_ne, mul_one])
      rw [hbij, Finset.card_product]
      have hcard_nz : ((Finset.univ : Finset (ZMod p)).filter (fun x1 => x1 ≠ 0)).card = p - 1 := by
        have h1 : (Finset.univ : Finset (ZMod p)).filter (fun x1 => x1 ≠ 0) = Finset.univ.erase 0 := by
          ext x; simp [Finset.mem_erase]
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
      rw [hcard_nz]
    have hroots : (((Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = (lam : ZMod p))).card : ℤ) =
        1 + jacobiSym ((lam : ZMod p).val : ℤ) p := by
      have hp2 : p ≠ 2 := by rcases hodd with ⟨m, hm⟩; omega
      have hleg : jacobiSym ((lam : ZMod p).val : ℤ) p = legendreSym p ((lam : ZMod p).val : ℤ) :=
        (jacobiSym.legendreSym.to_jacobiSym p _).symm
      rw [hleg]
      have hcast_lam : ((((lam : ZMod p).val : ℤ) : ZMod p)) = (lam : ZMod p) := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hne0 : (lam : ZMod p) ≠ 0 := lam.ne_zero
      by_cases hsq : IsSquare (lam : ZMod p)
      · rcases hsq with ⟨r, hr⟩
        have hr_ne : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr; exact hne0 hr
        have hneg_ne : -r ≠ r := by
          intro heq
          have h2r : (2 : ZMod p) * r = 0 := by linear_combination -heq
          have h2ne : (2 : ZMod p) ≠ 0 := by
            intro h0
            have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
            have := Nat.le_of_dvd (by norm_num) hd
            have := hp.two_le
            omega
          exact hr_ne ((mul_eq_zero.mp h2r).resolve_left h2ne)
        have hset : (Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = (lam : ZMod p)) = {r, -r} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
        rw [hset, Finset.card_pair hneg_ne.symm]
        have hleg1 : legendreSym p ((lam : ZMod p).val : ℤ) = 1 := by
          rw [legendreSym.eq_one_iff]
          · rw [hcast_lam]; exact ⟨r, hr⟩
          · rw [hcast_lam]; exact hne0
        rw [hleg1]; norm_num
      · have hset : (Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = (lam : ZMod p)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro y _ hy; exact hsq ⟨y, by rw [← sq, hy]⟩
        rw [hset, Finset.card_empty]
        have hlegm1 : legendreSym p ((lam : ZMod p).val : ℤ) = -1 := by
          rw [legendreSym.eq_neg_one_iff]
          rw [hcast_lam]; exact hsq
        rw [hlegm1]; norm_num
    have hcard_nat : Smod.card = 1 + (p - 1) * ((Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = (lam : ZMod p))).card := by
      conv_lhs => rw [hsplit]
      rw [Finset.card_union_of_disjoint hdisj, hzero, Finset.card_singleton, hnz]
    have hcard_Z : (Smod.card : ℤ) = (p : ℤ) + ((p : ℤ) - 1) * jacobiSym ((lam : ZMod p).val : ℤ) p := by
      have hp1 : 1 ≤ p := hp.one_le
      have h1 : (Smod.card : ℤ) = 1 + ((p : ℤ) - 1) * (((Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = (lam : ZMod p))).card : ℤ) := by
        rw [hcard_nat]; push_cast [Nat.cast_sub hp1]; ring
      rw [h1, hroots]; ring
    exact_mod_cast hcard_Z
  rw [hlift, Nat.cast_mul, Nat.cast_pow, hSmod_card, hj_eq]
  have hp_ne : (p : ℝ) ≠ 0 := by positivity
  field_simp [hp_ne]
  ring

/-- Odd-prime-power square-root uniqueness: if `p` is an odd prime, `1 ≤ e`, `p ∤ c`, and
`p^e ∣ (y₁^2 - y₂^2)` with `y₁, y₂ ∈ range (p^e)`, then `y₁ = y₂` or `y₁ + y₂ = p^e`. -/
private lemma odd_prime_pow_sq_roots_le_two {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : 1 ≤ e)
    (c : ℤ) (hc : ¬ (p : ℤ) ∣ c) :
    ((Finset.range (p ^ e)).filter (fun b : ℕ => ((p ^ e : ℕ) : ℤ) ∣ ((b : ℤ) ^ 2 - c))).card ≤ 2 := by
  set S := (Finset.range (p ^ e)).filter (fun b : ℕ => ((p ^ e : ℕ) : ℤ) ∣ ((b : ℤ) ^ 2 - c))
  by_cases hempty : S.Nonempty
  · rcases hempty with ⟨b₀, hb₀⟩
    rcases Finset.mem_filter.mp hb₀ with ⟨hb0_r, hb0_d⟩
    have hb0_lt : b₀ < p ^ e := Finset.mem_range.mp hb0_r
    have hb0_nd : ¬ (p : ℤ) ∣ (b₀ : ℤ) := by
      intro hd
      have hpe : (p : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p (by omega : e ≠ 0)
      have h1 : (p : ℤ) ∣ (b₀ : ℤ) ^ 2 - c := dvd_trans hpe hb0_d
      have h2 : (p : ℤ) ∣ (b₀ : ℤ) ^ 2 := dvd_pow hd (by norm_num)
      exact hc (by
        have hce : c = (b₀ : ℤ) ^ 2 - ((b₀ : ℤ) ^ 2 - c) := by ring
        rw [hce]; exact dvd_sub h2 h1)
    have hsub : S ⊆ {b₀, p ^ e - b₀} := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hb_r, hb_d⟩
      have hb_lt : b < p ^ e := Finset.mem_range.mp hb_r
      have hdiff : ((p ^ e : ℕ) : ℤ) ∣ ((b : ℤ) - (b₀ : ℤ)) * ((b : ℤ) + (b₀ : ℤ)) := by
        have h1 : ((b : ℤ) - (b₀ : ℤ)) * ((b : ℤ) + (b₀ : ℤ)) = ((b : ℤ) ^ 2 - c) - ((b₀ : ℤ) ^ 2 - c) := by ring
        rw [h1]; exact dvd_sub hb_d hb0_d
      have hnot_both : ¬ ((p : ℤ) ∣ ((b : ℤ) - (b₀ : ℤ)) ∧ (p : ℤ) ∣ ((b : ℤ) + (b₀ : ℤ))) := by
        rintro ⟨h1, h2⟩
        have h2b : (p : ℤ) ∣ 2 * (b₀ : ℤ) := by
          have : 2 * (b₀ : ℤ) = ((b : ℤ) + (b₀ : ℤ)) - ((b : ℤ) - (b₀ : ℤ)) := by ring
          rw [this]; exact dvd_sub h2 h1
        have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have hnot2 : ¬ (p : ℤ) ∣ 2 := by
          intro h2d
          have h2N : p ∣ 2 := Int.natCast_dvd_natCast.mp h2d
          have := Nat.le_of_dvd (by norm_num) h2N
          have := hp.two_le
          rcases hodd with ⟨m, hm⟩; omega
        exact hb0_nd ((hpZ.dvd_or_dvd h2b).resolve_left hnot2)
      -- Since `p` is prime and cannot divide both factors, `p^e` divides one of them.
      have hor : ((p ^ e : ℕ) : ℤ) ∣ ((b : ℤ) - (b₀ : ℤ)) ∨ ((p ^ e : ℕ) : ℤ) ∣ ((b : ℤ) + (b₀ : ℤ)) := by
        by_cases hp1 : (p : ℤ) ∣ ((b : ℤ) - (b₀ : ℤ))
        · left
          have hcop : IsCoprime ((p ^ e : ℕ) : ℤ) ((b : ℤ) + (b₀ : ℤ)) := by
            have hnot2 : ¬ (p : ℤ) ∣ ((b : ℤ) + (b₀ : ℤ)) := fun h2 => hnot_both ⟨hp1, h2⟩
            have hcop_p : IsCoprime (p : ℤ) ((b : ℤ) + (b₀ : ℤ)) := by
              rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def]
              have hgd := hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left p ((b : ℤ) + (b₀ : ℤ)).natAbs)
              rcases hgd with h1 | hself
              · simpa [Int.natAbs_natCast] using h1
              · exfalso; apply hnot2
                exact Int.natCast_dvd.mpr (hself ▸ Nat.gcd_dvd_right p ((b : ℤ) + (b₀ : ℤ)).natAbs)
            simpa [Nat.cast_pow] using hcop_p.pow_left (m := e)
          exact hcop.dvd_of_dvd_mul_right hdiff
        · right
          have hcop : IsCoprime ((p ^ e : ℕ) : ℤ) ((b : ℤ) - (b₀ : ℤ)) := by
            have hcop_p : IsCoprime (p : ℤ) ((b : ℤ) - (b₀ : ℤ)) := by
              rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def]
              have hgd := hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left p ((b : ℤ) - (b₀ : ℤ)).natAbs)
              rcases hgd with h1 | hself
              · simpa [Int.natAbs_natCast] using h1
              · exfalso; apply hp1
                exact Int.natCast_dvd.mpr (hself ▸ Nat.gcd_dvd_right p ((b : ℤ) - (b₀ : ℤ)).natAbs)
            simpa [Nat.cast_pow] using hcop_p.pow_left (m := e)
          exact hcop.dvd_of_dvd_mul_left hdiff
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hor with hd1 | hd2
      · left
        rcases hd1 with ⟨q, hq⟩
        have hq0 : q = 0 := by
          by_contra hqne
          have ha : ((p ^ e : ℕ) : ℤ) ≤ |(b : ℤ) - (b₀ : ℤ)| := by
            rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have := Int.one_le_abs hqne; nlinarith [Nat.cast_nonneg (α := ℤ) (p ^ e)]
          have hb' : |(b : ℤ) - (b₀ : ℤ)| < ((p ^ e : ℕ) : ℤ) := by rw [abs_lt]; constructor <;> omega
          omega
        rw [hq0, mul_zero] at hq; omega
      · right
        rcases hd2 with ⟨q, hq⟩
        have hb0_pos : 0 < b₀ := by
          by_contra h0; push_neg at h0
          have : b₀ = 0 := by omega
          rw [this] at hb0_nd; exact hb0_nd (dvd_zero _)
        have hq1 : q = 1 := by
          have hlo : (0 : ℤ) < (b : ℤ) + (b₀ : ℤ) := by omega
          have hhi : (b : ℤ) + (b₀ : ℤ) < 2 * ((p ^ e : ℕ) : ℤ) := by omega
          rw [hq] at hlo hhi
          have hp_pos : 0 < p := hp.pos
          have hpe_pos : (0 : ℤ) < ((p ^ e : ℕ) : ℤ) := by positivity
          nlinarith
        rw [hq1, mul_one] at hq; omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.card_empty]; norm_num

/-- Universal upper bound on the number of solutions `(b₁, b₂) ∈ [0, p^e)^2` to
`p^e ∣ (b₁^2 z₂ - b₂^2 z₁)` for primitive `z₁, z₂` and odd prime `p`: at most `(e + 1) * p^e`. -/
private lemma card_sq_pair_mod_prime_pow_le {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {z₁ z₂ : GaussianInt} (hz₁ : IsPrimitive z₁) (hz₂ : IsPrimitive z₂) :
    ∀ e : ℕ,
      ((Finset.range (p ^ e) ×ˢ Finset.range (p ^ e)).filter (fun bb =>
        ((p ^ e : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
        ((p ^ e : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im))).card ≤
      (e + 1) * p ^ e := by
  have hp_pos : 0 < p := hp.pos
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hprim1 : ¬ (p : ℤ) ∣ z₁.re ∨ ¬ (p : ℤ) ∣ z₁.im := by
    by_contra h; push_neg at h
    have hgd : p ∣ Int.gcd z₁.re z₁.im :=
      Nat.dvd_gcd (Int.natCast_dvd.mp h.1) (Int.natCast_dvd.mp h.2)
    rw [hz₁] at hgd; exact hp.not_dvd_one hgd
  have hprim2 : ¬ ((p : ℤ) ∣ z₂.re ∧ (p : ℤ) ∣ z₂.im) := by
    rintro ⟨h1, h2⟩
    have hgd : p ∣ Int.gcd z₂.re z₂.im :=
      Nat.dvd_gcd (Int.natCast_dvd.mp h1) (Int.natCast_dvd.mp h2)
    rw [hz₂] at hgd; exact hp.not_dvd_one hgd
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    by_cases he0 : e = 0
    · subst he0; simp
    · set T := (Finset.range (p ^ e) ×ˢ Finset.range (p ^ e)).filter (fun bb =>
          ((p ^ e : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
          ((p ^ e : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im))
      have hpart : T.card = (T.filter (fun bb => ¬ p ∣ bb.1)).card + (T.filter (fun bb => p ∣ bb.1)).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2))]
        congr 1; ext bb; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      rw [hpart]
      have hpe_dvd : (p : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p he0
      -- Helper: if `bb ∈ T` and `p ∤ bb.1`, then `p ∤ bb.2`.
      have hnd_b2 : ∀ bb ∈ T, ¬ p ∣ bb.1 → ¬ (p : ℤ) ∣ (bb.2 : ℤ) := by
        intro bb hbb hnd1 hd2
        rcases Finset.mem_filter.mp hbb with ⟨_, hre, him⟩
        have hre1 : (p : ℤ) ∣ (bb.1 : ℤ) ^ 2 * z₂.re := by
          have h1 := dvd_trans hpe_dvd hre
          have h2 : (p : ℤ) ∣ (bb.2 : ℤ) ^ 2 * z₁.re := dvd_mul_of_dvd_left (dvd_pow hd2 (by norm_num)) _
          have : (bb.1 : ℤ) ^ 2 * z₂.re = ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) + (bb.2 : ℤ) ^ 2 * z₁.re := by ring
          rw [this]; exact dvd_add h1 h2
        have him1 : (p : ℤ) ∣ (bb.1 : ℤ) ^ 2 * z₂.im := by
          have h1 := dvd_trans hpe_dvd him
          have h2 : (p : ℤ) ∣ (bb.2 : ℤ) ^ 2 * z₁.im := dvd_mul_of_dvd_left (dvd_pow hd2 (by norm_num)) _
          have : (bb.1 : ℤ) ^ 2 * z₂.im = ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im) + (bb.2 : ℤ) ^ 2 * z₁.im := by ring
          rw [this]; exact dvd_add h1 h2
        have hnd1sq : ¬ (p : ℤ) ∣ (bb.1 : ℤ) ^ 2 := fun h => hnd1 (Int.natCast_dvd_natCast.mp (hpZ.dvd_of_dvd_pow h))
        exact hprim2 ⟨(hpZ.dvd_or_dvd hre1).resolve_left hnd1sq, (hpZ.dvd_or_dvd him1).resolve_left hnd1sq⟩
      -- Part 1: `p ∤ bb.1` -> at most `2` choices of `bb.2` per `bb.1`, total `≤ 2 * p^e`.
      have hpart1 : (T.filter (fun bb => ¬ p ∣ bb.1)).card ≤ 2 * p ^ e := by
        have hfib : (T.filter (fun bb => ¬ p ∣ bb.1)).card =
            ∑ b₁ ∈ (Finset.range (p ^ e)).filter (fun b => ¬ p ∣ b),
              ((T.filter (fun bb => ¬ p ∣ bb.1)).filter (fun bb => bb.1 = b₁)).card := by
          refine Finset.card_eq_sum_card_fiberwise (fun bb hbb => ?_)
          rcases Finset.mem_filter.mp hbb with ⟨hT, hnd⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hT).1).1, hnd⟩
        rw [hfib]
        have hper : ∀ b₁ ∈ (Finset.range (p ^ e)).filter (fun b => ¬ p ∣ b),
            ((T.filter (fun bb => ¬ p ∣ bb.1)).filter (fun bb => bb.1 = b₁)).card ≤ 2 := by
          intro b₁ hb₁
          set F := (T.filter (fun bb => ¬ p ∣ bb.1)).filter (fun bb => bb.1 = b₁)
          by_cases hne : F.Nonempty
          · rcases hne with ⟨bb₀, hbb₀⟩
            have hbb₀_T : bb₀ ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hbb₀).1).1
            have hbb₀_nd1 : ¬ p ∣ bb₀.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hbb₀).1).2
            have hbb₀_fst : bb₀.1 = b₁ := (Finset.mem_filter.mp hbb₀).2
            have hbb₀_nd2 : ¬ (p : ℤ) ∣ (bb₀.2 : ℤ) := hnd_b2 bb₀ hbb₀_T hbb₀_nd1
            have hsub_b2 : (F.image Prod.snd).card = F.card := by
              refine Finset.card_image_of_injOn (fun x hx y hy hxy => ?_)
              exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy
            rw [← hsub_b2]
            have hcop_coord : ∀ a : ℤ, ¬ (p : ℤ) ∣ a → IsCoprime a ((p ^ e : ℕ) : ℤ) := by
              intro a ha
              have hcop_p : IsCoprime a (p : ℤ) := by
                rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def]
                rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right a.natAbs p) with h1 | hself
                · simpa [Int.natAbs_natCast] using h1
                · exfalso; exact ha (Int.natCast_dvd.mpr (hself ▸ Nat.gcd_dvd_left a.natAbs p))
              simpa [Nat.cast_pow] using hcop_p.pow_right (n := e)
            have hbound_via : ∀ (a₁ a₂ : ℤ), ¬ (p : ℤ) ∣ a₁ →
                (∀ bb ∈ F, ((p ^ e : ℕ) : ℤ) ∣ ((b₁ : ℤ) ^ 2 * a₂ - (bb.2 : ℤ) ^ 2 * a₁)) →
                (F.image Prod.snd).card ≤ 2 := by
              intro a₁ a₂ ha₁ hcongF
              rcases hcop_coord a₁ ha₁ with ⟨u, v, huv⟩
              set c0 : ℤ := u * (b₁ : ℤ) ^ 2 * a₂
              have hsub : F.image Prod.snd ⊆
                  (Finset.range (p ^ e)).filter (fun b₂ : ℕ => ((p ^ e : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - c0)) := by
                intro b₂ hb₂
                rcases Finset.mem_image.mp hb₂ with ⟨bb, hbb, rfl⟩
                have hpr := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hbb).1).1).1
                refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpr).2, ?_⟩
                have hid : (bb.2 : ℤ) ^ 2 - c0 =
                    -u * ((b₁ : ℤ) ^ 2 * a₂ - (bb.2 : ℤ) ^ 2 * a₁) + ((p ^ e : ℕ) : ℤ) * (v * (bb.2 : ℤ) ^ 2) := by
                  dsimp only [c0]; linear_combination -(bb.2 : ℤ) ^ 2 * huv
                rw [hid]; exact dvd_add (dvd_mul_of_dvd_right (hcongF bb hbb) _) (dvd_mul_right _ _)
              have hc0_nd : ¬ (p : ℤ) ∣ c0 := by
                intro hc0
                have hmem0 := Finset.mem_filter.mp (hsub (Finset.mem_image_of_mem Prod.snd hbb₀))
                have hd1 : (p : ℤ) ∣ (bb₀.2 : ℤ) ^ 2 - c0 := dvd_trans hpe_dvd hmem0.2
                have hsq : (p : ℤ) ∣ (bb₀.2 : ℤ) ^ 2 := by
                  have : (bb₀.2 : ℤ) ^ 2 = ((bb₀.2 : ℤ) ^ 2 - c0) + c0 := by ring
                  rw [this]; exact dvd_add hd1 hc0
                exact hbb₀_nd2 (hpZ.dvd_of_dvd_pow hsq)
              exact (Finset.card_le_card hsub).trans (odd_prime_pow_sq_roots_le_two hp hodd (by omega) c0 hc0_nd)
            rcases hprim1 with hnd | hnd
            · exact hbound_via z₁.re z₂.re hnd (fun bb hbb => by
                have h := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hbb).1).1).2.1
                rwa [(Finset.mem_filter.mp hbb).2] at h)
            · exact hbound_via z₁.im z₂.im hnd (fun bb hbb => by
                have h := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hbb).1).1).2.2
                rwa [(Finset.mem_filter.mp hbb).2] at h)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; norm_num
        calc ∑ b₁ ∈ (Finset.range (p ^ e)).filter (fun b => ¬ p ∣ b), _
            ≤ ∑ _b₁ ∈ (Finset.range (p ^ e)).filter (fun b => ¬ p ∣ b), 2 := Finset.sum_le_sum hper
          _ = (((Finset.range (p ^ e)).filter (fun b => ¬ p ∣ b)).card) * 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (p ^ e) * 2 := Nat.mul_le_mul_right 2 ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
          _ = 2 * p ^ e := mul_comm _ _
      -- Part 2: `p ∣ bb.1` -> if `e = 1`, only `(0, 0)` (total `1 ≤ p`, wait: `2*(p-1) + 1 ≤ 2*p`,
      -- so when `e = 1` we need `hpart1 + hpart2 ≤ 2 * p`, check `hpart1` on `e = 1`!).
      by_cases he1 : e = 1
      · subst he1
        have hpart1' : (T.filter (fun bb => ¬ p ∣ bb.1)).card ≤ 2 * (p - 1) := by
          have hfib : (T.filter (fun bb => ¬ p ∣ bb.1)).card =
              ∑ b₁ ∈ (Finset.range (p ^ 1)).filter (fun b => ¬ p ∣ b),
                ((T.filter (fun bb => ¬ p ∣ bb.1)).filter (fun bb => bb.1 = b₁)).card := by
            refine Finset.card_eq_sum_card_fiberwise (fun bb hbb => ?_)
            rcases Finset.mem_filter.mp hbb with ⟨hT, hnd⟩
            exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hT).1).1, hnd⟩
          have hcard_f : ((Finset.range (p ^ 1)).filter (fun b => ¬ p ∣ b)).card ≤ p - 1 := by
            have hsub : (Finset.range (p ^ 1)).filter (fun b => ¬ p ∣ b) ⊆ (Finset.range p).erase 0 := by
              intro b hb
              rcases Finset.mem_filter.mp hb with ⟨hr, hnd⟩
              refine Finset.mem_erase.mpr ⟨fun h0 => hnd (h0 ▸ dvd_zero p), by simpa [pow_one] using hr⟩
            calc ((Finset.range (p ^ 1)).filter (fun b => ¬ p ∣ b)).card
                ≤ ((Finset.range p).erase 0).card := Finset.card_le_card hsub
              _ = p - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hp_pos), Finset.card_range]
          -- Reuse exact same fiber bound ≤ 2
          have hper2 : ∀ b₁ ∈ (Finset.range (p ^ 1)).filter (fun b => ¬ p ∣ b),
              ((T.filter (fun bb => ¬ p ∣ bb.1)).filter (fun bb => bb.1 = b₁)).card ≤ 2 := by
            intro b₁ hb₁
            set F := (T.filter (fun bb => ¬ p ∣ bb.1)).filter (fun bb => bb.1 = b₁)
            by_cases hne : F.Nonempty
            · rcases hne with ⟨bb₀, hbb₀⟩
              have hbb₀_T : bb₀ ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hbb₀).1).1
              have hbb₀_nd1 : ¬ p ∣ bb₀.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hbb₀).1).2
              have hbb₀_nd2 : ¬ (p : ℤ) ∣ (bb₀.2 : ℤ) := hnd_b2 bb₀ hbb₀_T hbb₀_nd1
              have hsub_b2 : (F.image Prod.snd).card = F.card :=
                Finset.card_image_of_injOn (fun x hx y hy hxy =>
                  Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy)
              rw [← hsub_b2]
              have hbound_via : ∀ (a₁ a₂ : ℤ), ¬ (p : ℤ) ∣ a₁ →
                  (∀ bb ∈ F, ((p ^ 1 : ℕ) : ℤ) ∣ ((b₁ : ℤ) ^ 2 * a₂ - (bb.2 : ℤ) ^ 2 * a₁)) →
                  (F.image Prod.snd).card ≤ 2 := by
                intro a₁ a₂ ha₁ hcongF
                have hcop_p : IsCoprime a₁ ((p ^ 1 : ℕ) : ℤ) := by
                  rw [pow_one, Int.isCoprime_iff_gcd_eq_one, Int.gcd_def]
                  rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right a₁.natAbs p) with h1 | hself
                  · simpa [Int.natAbs_natCast] using h1
                  · exfalso; exact ha₁ (Int.natCast_dvd.mpr (hself ▸ Nat.gcd_dvd_left a₁.natAbs p))
                rcases hcop_p with ⟨u, v, huv⟩
                set c0 : ℤ := u * (b₁ : ℤ) ^ 2 * a₂
                have hsub : F.image Prod.snd ⊆
                    (Finset.range (p ^ 1)).filter (fun b₂ : ℕ => ((p ^ 1 : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - c0)) := by
                  intro b₂ hb₂
                  rcases Finset.mem_image.mp hb₂ with ⟨bb, hbb, rfl⟩
                  have hpr := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hbb).1).1).1
                  refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpr).2, ?_⟩
                  have hid : (bb.2 : ℤ) ^ 2 - c0 =
                      -u * ((b₁ : ℤ) ^ 2 * a₂ - (bb.2 : ℤ) ^ 2 * a₁) + ((p ^ 1 : ℕ) : ℤ) * (v * (bb.2 : ℤ) ^ 2) := by
                    dsimp only [c0]; linear_combination -(bb.2 : ℤ) ^ 2 * huv
                  rw [hid]; exact dvd_add (dvd_mul_of_dvd_right (hcongF bb hbb) _) (dvd_mul_right _ _)
                have hc0_nd : ¬ (p : ℤ) ∣ c0 := by
                  intro hc0
                  have hmem0 := Finset.mem_filter.mp (hsub (Finset.mem_image_of_mem Prod.snd hbb₀))
                  have hd1 : (p : ℤ) ∣ (bb₀.2 : ℤ) ^ 2 - c0 := by simpa [pow_one] using hmem0.2
                  have hsq : (p : ℤ) ∣ (bb₀.2 : ℤ) ^ 2 := by
                    have : (bb₀.2 : ℤ) ^ 2 = ((bb₀.2 : ℤ) ^ 2 - c0) + c0 := by ring
                    rw [this]; exact dvd_add hd1 hc0
                  exact hbb₀_nd2 (hpZ.dvd_of_dvd_pow hsq)
                exact (Finset.card_le_card hsub).trans (odd_prime_pow_sq_roots_le_two hp hodd le_rfl c0 hc0_nd)
              rcases hprim1 with hnd | hnd
              · exact hbound_via z₁.re z₂.re hnd (fun bb hbb => by
                  have h := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hbb).1).1).2.1
                  rwa [(Finset.mem_filter.mp hbb).2] at h)
              · exact hbound_via z₁.im z₂.im hnd (fun bb hbb => by
                  have h := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hbb).1).1).2.2
                  rwa [(Finset.mem_filter.mp hbb).2] at h)
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; norm_num
          rw [hfib]
          calc ∑ b₁ ∈ (Finset.range (p ^ 1)).filter (fun b => ¬ p ∣ b), _
              ≤ ∑ _b₁ ∈ (Finset.range (p ^ 1)).filter (fun b => ¬ p ∣ b), 2 := Finset.sum_le_sum hper2
            _ = (((Finset.range (p ^ 1)).filter (fun b => ¬ p ∣ b)).card) * 2 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ (p - 1) * 2 := Nat.mul_le_mul_right 2 hcard_f
            _ = 2 * (p - 1) := mul_comm _ _
        have hpart2_1 : (T.filter (fun bb => p ∣ bb.1)).card ≤ 1 := by
          have hsub : T.filter (fun bb => p ∣ bb.1) ⊆ {(0, 0)} := by
            intro bb hbb
            rcases Finset.mem_filter.mp hbb with ⟨hT, hd1⟩
            rcases Finset.mem_filter.mp hT with ⟨hpr, hre, him⟩
            rcases Finset.mem_product.mp hpr with ⟨hb1, hb2⟩
            have hb1_0 : bb.1 = 0 := Nat.eq_zero_of_dvd_of_lt hd1 (by simpa [pow_one] using Finset.mem_range.mp hb1)
            rw [hb1_0, Nat.cast_zero, zero_pow (by norm_num), zero_mul, zero_sub, dvd_neg, pow_one] at hre him
            have hd2Z : (p : ℤ) ∣ (bb.2 : ℤ) := by
              rcases hprim1 with hnd | hnd
              · exact hpZ.dvd_of_dvd_pow ((hpZ.dvd_or_dvd hre).resolve_right hnd)
              · exact hpZ.dvd_of_dvd_pow ((hpZ.dvd_or_dvd him).resolve_right hnd)
            have hb2_0 : bb.2 = 0 := Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.mp hd2Z)
              (by simpa [pow_one] using Finset.mem_range.mp hb2)
            exact Finset.mem_singleton.mpr (Prod.ext hb1_0 hb2_0)
          exact (Finset.card_le_card hsub).trans (by simp)
        have hp2 := hp.two_le
        rw [pow_one]; omega
      · -- Case `e ≥ 2`: `p ∣ bb.1` forces `p ∣ bb.2`, lifting from `e - 2` by factor `p^2`.
        have he2 : 2 ≤ e := by omega
        set e2 := e - 2
        have he_eq : e = e2 + 2 := by omega
        set T2 := (Finset.range (p ^ e2) ×ˢ Finset.range (p ^ e2)).filter (fun aa =>
            ((p ^ e2 : ℕ) : ℤ) ∣ ((aa.1 : ℤ) ^ 2 * z₂.re - (aa.2 : ℤ) ^ 2 * z₁.re) ∧
            ((p ^ e2 : ℕ) : ℤ) ∣ ((aa.1 : ℤ) ^ 2 * z₂.im - (aa.2 : ℤ) ^ 2 * z₁.im))
        have hpart2 : (T.filter (fun bb => p ∣ bb.1)).card ≤ p ^ 2 * T2.card := by
          have hinj : (T.filter (fun bb => p ∣ bb.1)).card ≤ ((Finset.range p ×ˢ Finset.range p) ×ˢ T2).card := by
            refine Finset.card_le_card_of_injOn
              (fun bb => (((bb.1 / p) / p ^ e2, (bb.2 / p) / p ^ e2), ((bb.1 / p) % p ^ e2, (bb.2 / p) % p ^ e2)))
              ?_ ?_
            · intro bb hbb
              rcases Finset.mem_filter.mp hbb with ⟨hT, hd1⟩
              rcases Finset.mem_filter.mp hT with ⟨hpr, hre, him⟩
              rcases Finset.mem_product.mp hpr with ⟨hb1, hb2⟩
              have hb1_lt : bb.1 < p ^ e := Finset.mem_range.mp hb1
              have hb2_lt : bb.2 < p ^ e := Finset.mem_range.mp hb2
              have hd2 : p ∣ bb.2 := by
                have hp2_dvd : ((p ^ 2 : ℕ) : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by
                  exact_mod_cast Nat.pow_dvd_pow p he2
                have hd1Z : (p : ℤ) ∣ (bb.1 : ℤ) := Int.natCast_dvd_natCast.mpr hd1
                have hd1_sq : (p : ℤ) ^ 2 ∣ (bb.1 : ℤ) ^ 2 := pow_dvd_pow_of_dvd hd1Z 2
                have hre_p : (p : ℤ) ∣ (bb.2 : ℤ) ^ 2 * z₁.re := by
                  have h1 := dvd_trans hpe_dvd hre
                  have h2 : (p : ℤ) ∣ (bb.1 : ℤ) ^ 2 * z₂.re := dvd_mul_of_dvd_left (dvd_pow hd1Z (by norm_num)) _
                  have : (bb.2 : ℤ) ^ 2 * z₁.re = (bb.1 : ℤ) ^ 2 * z₂.re - ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) := by ring
                  rw [this]; exact dvd_sub h2 h1
                have him_p : (p : ℤ) ∣ (bb.2 : ℤ) ^ 2 * z₁.im := by
                  have h1 := dvd_trans hpe_dvd him
                  have h2 : (p : ℤ) ∣ (bb.1 : ℤ) ^ 2 * z₂.im := dvd_mul_of_dvd_left (dvd_pow hd1Z (by norm_num)) _
                  have : (bb.2 : ℤ) ^ 2 * z₁.im = (bb.1 : ℤ) ^ 2 * z₂.im - ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im) := by ring
                  rw [this]; exact dvd_sub h2 h1
                have hd2Z : (p : ℤ) ∣ (bb.2 : ℤ) := by
                  rcases hprim1 with hnd | hnd
                  · exact hpZ.dvd_of_dvd_pow ((hpZ.dvd_or_dvd hre_p).resolve_right hnd)
                  · exact hpZ.dvd_of_dvd_pow ((hpZ.dvd_or_dvd him_p).resolve_right hnd)
                exact Int.natCast_dvd_natCast.mp hd2Z
              have hpe_fac : p ^ e = p * (p ^ e2 * p) := by
                rw [he_eq, pow_add, pow_two]; ring
              have ha1_lt : bb.1 / p < p ^ e2 * p := Nat.div_lt_of_lt_mul (by rwa [← hpe_fac])
              have ha2_lt : bb.2 / p < p ^ e2 * p := Nat.div_lt_of_lt_mul (by rwa [← hpe_fac])
              have hq1_lt : (bb.1 / p) / p ^ e2 < p := Nat.div_lt_of_lt_mul ha1_lt
              have hq2_lt : (bb.2 / p) / p ^ e2 < p := Nat.div_lt_of_lt_mul ha2_lt
              have hpe2_pos : 0 < p ^ e2 := by positivity
              have hr1_lt : (bb.1 / p) % p ^ e2 < p ^ e2 := Nat.mod_lt _ hpe2_pos
              have hr2_lt : (bb.2 / p) % p ^ e2 < p ^ e2 := Nat.mod_lt _ hpe2_pos
              -- Cancel `p^2` from `p^e ∣ (bb.1^2 z₂ - bb.2^2 z₁)`
              have hcancel : ∀ a₁ a₂ : ℤ,
                  ((p ^ e : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * a₂ - (bb.2 : ℤ) ^ 2 * a₁) →
                  ((p ^ e2 : ℕ) : ℤ) ∣ ((((bb.1 / p) % p ^ e2 : ℕ) : ℤ) ^ 2 * a₂ - (((bb.2 / p) % p ^ e2 : ℕ) : ℤ) ^ 2 * a₁) := by
                intro a₁ a₂ hd
                have h1 : (bb.1 : ℤ) = (p : ℤ) * ((bb.1 / p : ℕ) : ℤ) := by
                  exact_mod_cast (Nat.mul_div_cancel' hd1).symm
                have h2 : (bb.2 : ℤ) = (p : ℤ) * ((bb.2 / p : ℕ) : ℤ) := by
                  exact_mod_cast (Nat.mul_div_cancel' hd2).symm
                have hp_split : ((p ^ e : ℕ) : ℤ) = (p : ℤ) ^ 2 * ((p ^ e2 : ℕ) : ℤ) := by
                  rw [he_eq, pow_add]; push_cast; ring
                rw [h1, h2, hp_split] at hd
                have hd' : ((p ^ e2 : ℕ) : ℤ) ∣ (((bb.1 / p : ℕ) : ℤ) ^ 2 * a₂ - ((bb.2 / p : ℕ) : ℤ) ^ 2 * a₁) := by
                  rcases hd with ⟨q, hq⟩
                  refine ⟨q, ?_⟩
                  have hmul : (p : ℤ) ^ 2 * (((bb.1 / p : ℕ) : ℤ) ^ 2 * a₂ - ((bb.2 / p : ℕ) : ℤ) ^ 2 * a₁) =
                      (p : ℤ) ^ 2 * (((p ^ e2 : ℕ) : ℤ) * q) := by linear_combination hq
                  exact mul_left_cancel₀ (by positivity : (p : ℤ) ^ 2 ≠ 0) hmul
                have hm1 : ((bb.1 / p : ℕ) : ℤ) ≡ (((bb.1 / p) % p ^ e2 : ℕ) : ℤ) [ZMOD ((p ^ e2 : ℕ) : ℤ)] := by
                  rw [Int.modEq_iff_dvd]
                  have hdm := Nat.div_add_mod (bb.1 / p) (p ^ e2)
                  refine ⟨-(((bb.1 / p) / p ^ e2 : ℕ) : ℤ), ?_⟩
                  have hdmZ : ((p ^ e2 : ℕ) : ℤ) * (((bb.1 / p) / p ^ e2 : ℕ) : ℤ) + (((bb.1 / p) % p ^ e2 : ℕ) : ℤ) =
                      ((bb.1 / p : ℕ) : ℤ) := by exact_mod_cast hdm
                  linarith
                have hm2 : ((bb.2 / p : ℕ) : ℤ) ≡ (((bb.2 / p) % p ^ e2 : ℕ) : ℤ) [ZMOD ((p ^ e2 : ℕ) : ℤ)] := by
                  rw [Int.modEq_iff_dvd]
                  have hdm := Nat.div_add_mod (bb.2 / p) (p ^ e2)
                  refine ⟨-(((bb.2 / p) / p ^ e2 : ℕ) : ℤ), ?_⟩
                  have hdmZ : ((p ^ e2 : ℕ) : ℤ) * (((bb.2 / p) / p ^ e2 : ℕ) : ℤ) + (((bb.2 / p) % p ^ e2 : ℕ) : ℤ) =
                      ((bb.2 / p : ℕ) : ℤ) := by exact_mod_cast hdm
                  linarith
                have hcong_diff : (((bb.1 / p : ℕ) : ℤ) ^ 2 * a₂ - ((bb.2 / p : ℕ) : ℤ) ^ 2 * a₁) ≡
                    ((((bb.1 / p) % p ^ e2 : ℕ) : ℤ) ^ 2 * a₂ - (((bb.2 / p) % p ^ e2 : ℕ) : ℤ) ^ 2 * a₁)
                    [ZMOD ((p ^ e2 : ℕ) : ℤ)] :=
                  ((hm1.pow 2).mul_right a₂).sub ((hm2.pow 2).mul_right a₁)
                have hd_diff : ((p ^ e2 : ℕ) : ℤ) ∣
                    (((((bb.1 / p) % p ^ e2 : ℕ) : ℤ) ^ 2 * a₂ - (((bb.2 / p) % p ^ e2 : ℕ) : ℤ) ^ 2 * a₁) -
                    (((bb.1 / p : ℕ) : ℤ) ^ 2 * a₂ - ((bb.2 / p : ℕ) : ℤ) ^ 2 * a₁)) :=
                  Int.modEq_iff_dvd.mp hcong_diff
                have hsum := dvd_add hd_diff hd'
                simpa [sub_add_cancel] using hsum
              refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_range.mpr hq1_lt, Finset.mem_range.mpr hq2_lt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr1_lt, Finset.mem_range.mpr hr2_lt⟩,
                  hcancel z₁.re z₂.re hre, hcancel z₁.im z₂.im him⟩⟩)
            · intro b₁ hb₁ b₂ hb₂ heq
              have hd1_1 : p ∣ b₁.1 := (Finset.mem_filter.mp hb₁).2
              have hd1_2 : p ∣ b₂.1 := (Finset.mem_filter.mp hb₂).2
              have hq1 : (b₁.1 / p) / p ^ e2 = (b₂.1 / p) / p ^ e2 := congrArg (fun x => x.1.1) heq
              have hq2 : (b₁.2 / p) / p ^ e2 = (b₂.2 / p) / p ^ e2 := congrArg (fun x => x.1.2) heq
              have hr1 : (b₁.1 / p) % p ^ e2 = (b₂.1 / p) % p ^ e2 := congrArg (fun x => x.2.1) heq
              have hr2 : (b₁.2 / p) % p ^ e2 = (b₂.2 / p) % p ^ e2 := congrArg (fun x => x.2.2) heq
              have ha1 : b₁.1 / p = b₂.1 / p := by
                rw [← Nat.div_add_mod (b₁.1 / p) (p ^ e2), ← Nat.div_add_mod (b₂.1 / p) (p ^ e2), hq1, hr1]
              have ha2 : b₁.2 / p = b₂.2 / p := by
                rw [← Nat.div_add_mod (b₁.2 / p) (p ^ e2), ← Nat.div_add_mod (b₂.2 / p) (p ^ e2), hq2, hr2]
              have hget_d2 : ∀ bb ∈ T.filter (fun bb => p ∣ bb.1), p ∣ bb.2 := by
                intro bb hbb
                rcases Finset.mem_filter.mp hbb with ⟨hT, hd1⟩
                rcases Finset.mem_filter.mp hT with ⟨_, hre, him⟩
                have hd1Z : (p : ℤ) ∣ (bb.1 : ℤ) := Int.natCast_dvd_natCast.mpr hd1
                have hre_p : (p : ℤ) ∣ (bb.2 : ℤ) ^ 2 * z₁.re := by
                  have h1 := dvd_trans hpe_dvd hre
                  have h2 : (p : ℤ) ∣ (bb.1 : ℤ) ^ 2 * z₂.re := dvd_mul_of_dvd_left (dvd_pow hd1Z (by norm_num)) _
                  have : (bb.2 : ℤ) ^ 2 * z₁.re = (bb.1 : ℤ) ^ 2 * z₂.re - ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) := by ring
                  rw [this]; exact dvd_sub h2 h1
                have him_p : (p : ℤ) ∣ (bb.2 : ℤ) ^ 2 * z₁.im := by
                  have h1 := dvd_trans hpe_dvd him
                  have h2 : (p : ℤ) ∣ (bb.1 : ℤ) ^ 2 * z₂.im := dvd_mul_of_dvd_left (dvd_pow hd1Z (by norm_num)) _
                  have : (bb.2 : ℤ) ^ 2 * z₁.im = (bb.1 : ℤ) ^ 2 * z₂.im - ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im) := by ring
                  rw [this]; exact dvd_sub h2 h1
                exact Int.natCast_dvd_natCast.mp (by
                  rcases hprim1 with hnd | hnd
                  · exact hpZ.dvd_of_dvd_pow ((hpZ.dvd_or_dvd hre_p).resolve_right hnd)
                  · exact hpZ.dvd_of_dvd_pow ((hpZ.dvd_or_dvd him_p).resolve_right hnd))
              have hd2_1 := hget_d2 b₁ hb₁
              have hd2_2 := hget_d2 b₂ hb₂
              exact Prod.ext
                (by rw [← Nat.mul_div_cancel' hd1_1, ← Nat.mul_div_cancel' hd1_2, ha1])
                (by rw [← Nat.mul_div_cancel' hd2_1, ← Nat.mul_div_cancel' hd2_2, ha2])
          refine hinj.trans ?_
          rw [Finset.card_product, Finset.card_product, Finset.card_range, ← sq]
        have hT2_le : T2.card ≤ (e2 + 1) * p ^ e2 := ih e2 (by omega)
        have hpart2_le : (T.filter (fun bb => p ∣ bb.1)).card ≤ (e2 + 1) * p ^ e := by
          calc (T.filter (fun bb => p ∣ bb.1)).card
              ≤ p ^ 2 * T2.card := hpart2
            _ ≤ p ^ 2 * ((e2 + 1) * p ^ e2) := Nat.mul_le_mul_left _ hT2_le
            _ = (e2 + 1) * (p ^ e2 * p ^ 2) := by ring
            _ = (e2 + 1) * p ^ e := by rw [← pow_add, ← he_eq]
        have htot : 2 * p ^ e + (e2 + 1) * p ^ e = (e + 1) * p ^ e := by
          have : 2 + (e2 + 1) = e + 1 := by omega
          rw [← add_mul, this]
        omega

/-! ### Section 2c: Universal Bounds on `localS2Factor` and `oddLocalDensityS0`/`S2` -/

/-- For an odd prime `p ∉ S` and primitive `z₁, z₂`,
`localS2Factor P₀ S z₁ z₂ p ≤ padicValNat p |gCross z₁ z₂| + 1`. -/
theorem localS2Factor_not_mem_le (P₀ : ℕ) {S : Finset ℕ} {z₁ z₂ : GaussianInt} {p : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hp_not : p ∉ S)
    (hz₁ : IsPrimitive z₁) (hz₂ : IsPrimitive z₂) :
    localS2Factor P₀ S z₁ z₂ p ≤ ((padicValNat p (gCross z₁ z₂).natAbs + 1 : ℕ) : ℝ) := by
  have hp_pos : 0 < p := hp.pos
  set e := padicValNat p (gCross z₁ z₂).natAbs
  unfold localS2Factor
  rw [dif_pos hp_pos]
  dsimp only
  rw [if_neg hp_not, add_zero]
  set T1 := (Finset.range (p ^ (e + 1)) ×ˢ Finset.range (p ^ (e + 1))).filter (fun bb =>
      ((p ^ e : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
      ((p ^ e : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im))
  set T0 := (Finset.range (p ^ e) ×ˢ Finset.range (p ^ e)).filter (fun bb =>
      ((p ^ e : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
      ((p ^ e : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im))
  have hsub : ((Finset.range (p ^ (e + 1)) ×ˢ Finset.range (p ^ (e + 1))).filter (fun bb =>
      (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ ¬ p ∣ bb.1) ∧
      (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm) ∨ ¬ p ∣ bb.2) ∧
      ((p ^ e : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
      ((p ^ e : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im))) ⊆ T1 := by
    intro bb hbb
    rcases Finset.mem_filter.mp hbb with ⟨hpr, _, _, hre, him⟩
    exact Finset.mem_filter.mpr ⟨hpr, hre, him⟩
  have hT1_le : T1.card ≤ p ^ 2 * T0.card := by
    have hinj : T1.card ≤ ((Finset.range p ×ˢ Finset.range p) ×ˢ T0).card := by
      refine Finset.card_le_card_of_injOn
        (fun bb => ((bb.1 / p ^ e, bb.2 / p ^ e), (bb.1 % p ^ e, bb.2 % p ^ e))) ?_ ?_
      · intro bb hbb
        rcases Finset.mem_filter.mp hbb with ⟨hpr, hre, him⟩
        rcases Finset.mem_product.mp hpr with ⟨hb1, hb2⟩
        have hb1_lt : bb.1 < p ^ e * p := by simpa [pow_succ] using Finset.mem_range.mp hb1
        have hb2_lt : bb.2 < p ^ e * p := by simpa [pow_succ] using Finset.mem_range.mp hb2
        have hpe_pos : 0 < p ^ e := by positivity
        have hred : ∀ a₁ a₂ : ℤ,
            ((p ^ e : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * a₂ - (bb.2 : ℤ) ^ 2 * a₁) →
            ((p ^ e : ℕ) : ℤ) ∣ (((bb.1 % p ^ e : ℕ) : ℤ) ^ 2 * a₂ - ((bb.2 % p ^ e : ℕ) : ℤ) ^ 2 * a₁) := by
          intro a₁ a₂ hd
          have hm1 : (bb.1 : ℤ) ≡ ((bb.1 % p ^ e : ℕ) : ℤ) [ZMOD ((p ^ e : ℕ) : ℤ)] := by
            rw [Int.modEq_iff_dvd]
            refine ⟨-((bb.1 / p ^ e : ℕ) : ℤ), ?_⟩
            have hdmZ : ((p ^ e : ℕ) : ℤ) * ((bb.1 / p ^ e : ℕ) : ℤ) + ((bb.1 % p ^ e : ℕ) : ℤ) =
                (bb.1 : ℤ) := by exact_mod_cast Nat.div_add_mod bb.1 (p ^ e)
            linarith
          have hm2 : (bb.2 : ℤ) ≡ ((bb.2 % p ^ e : ℕ) : ℤ) [ZMOD ((p ^ e : ℕ) : ℤ)] := by
            rw [Int.modEq_iff_dvd]
            refine ⟨-((bb.2 / p ^ e : ℕ) : ℤ), ?_⟩
            have hdmZ : ((p ^ e : ℕ) : ℤ) * ((bb.2 / p ^ e : ℕ) : ℤ) + ((bb.2 % p ^ e : ℕ) : ℤ) =
                (bb.2 : ℤ) := by exact_mod_cast Nat.div_add_mod bb.2 (p ^ e)
            linarith
          have hcd := ((hm1.pow 2).mul_right a₂).sub ((hm2.pow 2).mul_right a₁)
          simpa [sub_add_cancel] using dvd_add (Int.modEq_iff_dvd.mp hcd) hd
        refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hb1_lt),
           Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hb2_lt)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (Nat.mod_lt _ hpe_pos), Finset.mem_range.mpr (Nat.mod_lt _ hpe_pos)⟩,
            hred z₁.re z₂.re hre, hred z₁.im z₂.im him⟩⟩)
      · intro b₁ _ b₂ _ heq
        have hq1 : b₁.1 / p ^ e = b₂.1 / p ^ e := congrArg (fun x => x.1.1) heq
        have hq2 : b₁.2 / p ^ e = b₂.2 / p ^ e := congrArg (fun x => x.1.2) heq
        have hr1 : b₁.1 % p ^ e = b₂.1 % p ^ e := congrArg (fun x => x.2.1) heq
        have hr2 : b₁.2 % p ^ e = b₂.2 % p ^ e := congrArg (fun x => x.2.2) heq
        exact Prod.ext
          (by rw [← Nat.div_add_mod b₁.1 (p ^ e), ← Nat.div_add_mod b₂.1 (p ^ e), hq1, hr1])
          (by rw [← Nat.div_add_mod b₁.2 (p ^ e), ← Nat.div_add_mod b₂.2 (p ^ e), hq2, hr2])
    refine hinj.trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_range, ← sq]
  have hT0_le : T0.card ≤ (e + 1) * p ^ e := card_sq_pair_mod_prime_pow_le hp hodd hz₁ hz₂ e
  have hcard_le : ((Finset.range (p ^ (e + 1)) ×ˢ Finset.range (p ^ (e + 1))).filter (fun bb =>
      (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ ¬ p ∣ bb.1) ∧
      (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm) ∨ ¬ p ∣ bb.2) ∧
      ((p ^ e : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
      ((p ^ e : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im))).card ≤
      (e + 1) * p ^ (e + 2) := by
    calc _ ≤ T1.card := Finset.card_le_card hsub
      _ ≤ p ^ 2 * T0.card := hT1_le
      _ ≤ p ^ 2 * ((e + 1) * p ^ e) := Nat.mul_le_mul_left _ hT0_le
      _ = (e + 1) * (p ^ e * p ^ 2) := by ring
      _ = (e + 1) * p ^ (e + 2) := by rw [← pow_add]
  have hcard_R : (((Finset.range (p ^ (e + 1)) ×ˢ Finset.range (p ^ (e + 1))).filter (fun bb =>
      (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ ¬ p ∣ bb.1) ∧
      (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm) ∨ ¬ p ∣ bb.2) ∧
      ((p ^ e : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
      ((p ^ e : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im))).card : ℝ) ≤
      ((e + 1 : ℕ) : ℝ) * (p : ℝ) ^ (e + 2) := by exact_mod_cast hcard_le
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (p : ℝ) ^ (e + 2))).mpr hcard_R

/-- For an odd prime `p ∈ S` (with `p ≤ P₀`) and primitive `z₁, z₂`:
if `p ∣ gCross z₁ z₂` then `localS2Factor P₀ S z₁ z₂ p ≤ (e + 2) / p`,
otherwise `localS2Factor P₀ S z₁ z₂ p ≤ 1 / p^2`. -/
theorem localS2Factor_mem_le (P₀ : ℕ) {S : Finset ℕ} {z₁ z₂ : GaussianInt} {p : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hp_mem : p ∈ S) (hp_le : p ≤ P₀)
    (hz₁ : IsPrimitive z₁) (hz₂ : IsPrimitive z₂) :
    localS2Factor P₀ S z₁ z₂ p ≤
      if (p : ℤ) ∣ gCross z₁ z₂ then
        ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ) / (p : ℝ)
      else 1 / ((p : ℝ) ^ 2) := by
  by_cases hdvd : (p : ℤ) ∣ gCross z₁ z₂
  · rw [if_pos hdvd]
    have hp_pos : 0 < p := hp.pos
    set e := padicValNat p (gCross z₁ z₂).natAbs
    unfold localS2Factor
    rw [dif_pos hp_pos]
    dsimp only
    rw [if_pos hp_mem]
    set T := (Finset.range (p ^ (e + 1)) ×ˢ Finset.range (p ^ (e + 1))).filter (fun bb =>
        ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
        ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im))
    have hsub : ((Finset.range (p ^ (e + 1)) ×ˢ Finset.range (p ^ (e + 1))).filter (fun bb =>
        (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ ¬ p ∣ bb.1) ∧
        (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm) ∨ ¬ p ∣ bb.2) ∧
        ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
        ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im))) ⊆ T := by
      intro bb hbb
      rcases Finset.mem_filter.mp hbb with ⟨hpr, _, _, hre, him⟩
      exact Finset.mem_filter.mpr ⟨hpr, hre, him⟩
    have hcard_le : T.card ≤ (e + 2) * p ^ (e + 1) :=
      card_sq_pair_mod_prime_pow_le hp hodd hz₁ hz₂ (e + 1)
    have hcard_R : (((Finset.range (p ^ (e + 1)) ×ˢ Finset.range (p ^ (e + 1))).filter (fun bb =>
        (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ ¬ p ∣ bb.1) ∧
        (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm) ∨ ¬ p ∣ bb.2) ∧
        ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
        ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im))).card : ℝ) ≤
        ((e + 2 : ℕ) : ℝ) * (p : ℝ) ^ (e + 1) := by
      exact_mod_cast (Finset.card_le_card hsub).trans hcard_le
    have hp_ne : (p : ℝ) ≠ 0 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ * (p : ℝ) ≤ (((e + 2 : ℕ) : ℝ) * (p : ℝ) ^ (e + 1)) * (p : ℝ) :=
          mul_le_mul_of_nonneg_right hcard_R (by positivity)
      _ = ((e + 2 : ℕ) : ℝ) * (p : ℝ) ^ (e + 2) := by
          rw [mul_assoc, ← pow_succ]
  · rw [if_neg hdvd]
    rw [localS2Factor_eq_localS0Factor_of_not_dvd S hp (fun _ => hp_le) hdvd]
    exact localS0Factor_mem_le P₀ z₁ z₂ hp_mem

lemma oddLocalDensityS0_eq_prod_oddPrimesLe {P₀ : ℕ} {S : Finset ℕ} {z₁ z₂ : GaussianInt}
    (hS : S ⊆ oddPrimesLe P₀) (hz₁ : z₁.norm ≠ 0) (hz₂ : z₂.norm ≠ 0) :
    oddLocalDensityS0 P₀ S z₁ z₂ = ∏ p ∈ oddPrimesLe P₀, localS0Factor P₀ S z₁ z₂ p := by
  unfold oddLocalDensityS0
  set U := S ∪ ((z₁.norm.natAbs * z₂.norm.natAbs).primeFactors.filter (fun p => Odd p ∧ p ≤ P₀))
  have hsub : U ⊆ oddPrimesLe P₀ := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpS | hpf
    · exact hS hpS
    · rcases Finset.mem_filter.mp hpf with ⟨hmem, hodd, hle⟩
      exact mem_oddPrimesLe_iff.mpr ⟨Nat.prime_of_mem_primeFactors hmem, hodd, hle⟩
  refine Finset.prod_subset hsub ?_
  intro p hp hp_not
  have hp_info := mem_oddPrimesLe_iff.mp hp
  have hp_notS : p ∉ S := fun h => hp_not (Finset.mem_union_left _ h)
  have hprod_ne : z₁.norm.natAbs * z₂.norm.natAbs ≠ 0 :=
    mul_ne_zero (Int.natAbs_ne_zero.mpr hz₁) (Int.natAbs_ne_zero.mpr hz₂)
  have hnd_prod : ¬ p ∣ z₁.norm.natAbs * z₂.norm.natAbs := by
    intro hd
    apply hp_not
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hp_info.2.1, hp_info.2.2⟩)
    exact Nat.mem_primeFactors.mpr ⟨hp_info.1, hd, hprod_ne⟩
  have hnd1 : ¬ (p : ℤ) ∣ z₁.norm := fun h =>
    hnd_prod (dvd_mul_of_dvd_left (Int.natCast_dvd.mp h) _)
  have hnd2 : ¬ (p : ℤ) ∣ z₂.norm := fun h =>
    hnd_prod (dvd_mul_of_dvd_right (Int.natCast_dvd.mp h) _)
  exact localS0Factor_eq_one_of_not_mem_not_dvd hp_notS hnd1 hnd2

lemma oddLocalDensityS2_eq_prod_oddPrimesLe_mul_big {P₀ : ℕ} {S : Finset ℕ} {z₁ z₂ : GaussianInt}
    (hS : S ⊆ oddPrimesLe P₀) (hz₁ : z₁.norm ≠ 0) (hz₂ : z₂.norm ≠ 0)
    (hcross : gCross z₁ z₂ ≠ 0) :
    oddLocalDensityS2 P₀ S z₁ z₂ =
      (∏ p ∈ oddPrimesLe P₀, localS2Factor P₀ S z₁ z₂ p) *
      (∏ p ∈ bigOddPrimes P₀ z₁ z₂, localS2Factor P₀ ∅ z₁ z₂ p) := by
  have hdisj : Disjoint (oddPrimesLe P₀) (bigOddPrimes P₀ z₁ z₂) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have hle := (mem_oddPrimesLe_iff.mp h1).2.2
    have hgt := (mem_bigOddPrimes_iff.mp h2).2.2.1
    omega
  have hbig_eq : ∏ p ∈ bigOddPrimes P₀ z₁ z₂, localS2Factor P₀ S z₁ z₂ p =
      ∏ p ∈ bigOddPrimes P₀ z₁ z₂, localS2Factor P₀ ∅ z₁ z₂ p := by
    refine Finset.prod_congr rfl fun p hp => localS2Factor_congr_mem ?_
    have hgt := (mem_bigOddPrimes_iff.mp hp).2.2.1
    have hp_notS : p ∉ S := fun h => by
      have hle := (mem_oddPrimesLe_iff.mp (hS h)).2.2; omega
    simp [hp_notS]
  rw [← hbig_eq, ← Finset.prod_union hdisj]
  unfold oddLocalDensityS2
  have hsub : relPrimesS2 P₀ S z₁ z₂ ⊆ oddPrimesLe P₀ ∪ bigOddPrimes P₀ z₁ z₂ := by
    intro p hp
    unfold relPrimesS2 at hp
    rcases Finset.mem_union.mp hp with hp1 | hp_cross
    · rcases Finset.mem_union.mp hp1 with hpS | hp_norm
      · exact Finset.mem_union_left _ (hS hpS)
      · rcases Finset.mem_filter.mp hp_norm with ⟨hmem, hodd, hle⟩
        exact Finset.mem_union_left _ (mem_oddPrimesLe_iff.mpr
          ⟨Nat.prime_of_mem_primeFactors hmem, hodd, hle⟩)
    · rcases Finset.mem_filter.mp hp_cross with ⟨hmem, hodd⟩
      rcases Nat.mem_primeFactors.mp hmem with ⟨hpr, hdvd, hne⟩
      by_cases hle : p ≤ P₀
      · exact Finset.mem_union_left _ (mem_oddPrimesLe_iff.mpr ⟨hpr, hodd, hle⟩)
      · exact Finset.mem_union_right _ (mem_bigOddPrimes_iff.mpr ⟨hpr, hodd, by omega, hdvd, hne⟩)
  refine Finset.prod_subset hsub ?_
  intro p hp hp_not
  have hprime_odd : p.Prime ∧ Odd p := by
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact ⟨(mem_oddPrimesLe_iff.mp h1).1, (mem_oddPrimesLe_iff.mp h1).2.1⟩
    · exact ⟨(mem_bigOddPrimes_iff.mp h2).1, (mem_bigOddPrimes_iff.mp h2).2.1⟩
  have hp_notS : p ∉ S := fun h => hp_not (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hcross_ne : (gCross z₁ z₂).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hcross
  have hnd_cross : ¬ (p : ℤ) ∣ gCross z₁ z₂ := by
    intro hd
    apply hp_not
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hprime_odd.2⟩)
    exact Nat.mem_primeFactors.mpr ⟨hprime_odd.1, Int.natCast_dvd.mp hd, hcross_ne⟩
  rw [localS2Factor_eq_localS0Factor_of_not_dvd S hprime_odd.1 (fun h => (hp_notS h).elim) hnd_cross]
  by_cases hle : p ≤ P₀
  · have hprod_ne : z₁.norm.natAbs * z₂.norm.natAbs ≠ 0 :=
      mul_ne_zero (Int.natAbs_ne_zero.mpr hz₁) (Int.natAbs_ne_zero.mpr hz₂)
    have hnd_prod : ¬ p ∣ z₁.norm.natAbs * z₂.norm.natAbs := by
      intro hd
      apply hp_not
      refine Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime_odd.1, hd, hprod_ne⟩, hprime_odd.2, hle⟩))
    exact localS0Factor_eq_one_of_not_mem_not_dvd hp_notS
      (fun h => hnd_prod (dvd_mul_of_dvd_left (Int.natCast_dvd.mp h) _))
      (fun h => hnd_prod (dvd_mul_of_dvd_right (Int.natCast_dvd.mp h) _))
  · unfold localS0Factor
    rw [if_neg hp_notS, if_neg hle]

lemma oddLocalDensityS0_nonneg (P₀ : ℕ) (S : Finset ℕ) (z₁ z₂ : GaussianInt) :
    0 ≤ oddLocalDensityS0 P₀ S z₁ z₂ :=
  Finset.prod_nonneg fun p _ => localS0Factor_nonneg P₀ S z₁ z₂ p

lemma oddLocalDensityS2_nonneg (P₀ : ℕ) (S : Finset ℕ) (z₁ z₂ : GaussianInt) :
    0 ≤ oddLocalDensityS2 P₀ S z₁ z₂ :=
  Finset.prod_nonneg fun p _ => localS2Factor_nonneg P₀ S z₁ z₂ p

lemma oddLocalDensityS0_le {P₀ : ℕ} {S : Finset ℕ} {z₁ z₂ : GaussianInt}
    (hS : S ⊆ oddPrimesLe P₀) (hz₁ : z₁.norm ≠ 0) (hz₂ : z₂.norm ≠ 0) :
    oddLocalDensityS0 P₀ S z₁ z₂ ≤ ∏ p ∈ S, (1 / ((p : ℝ) ^ 2)) := by
  rw [oddLocalDensityS0_eq_prod_oddPrimesLe hS hz₁ hz₂, ← Finset.prod_sdiff hS]
  have h1 : ∏ p ∈ oddPrimesLe P₀ \ S, localS0Factor P₀ S z₁ z₂ p ≤ 1 :=
    Finset.prod_le_one₀ (fun p _ => localS0Factor_nonneg P₀ S z₁ z₂ p)
      (fun p hp => localS0Factor_not_mem_le_one P₀ z₁ z₂ (Finset.mem_sdiff.mp hp).2)
  have h2 : ∏ p ∈ S, localS0Factor P₀ S z₁ z₂ p ≤ ∏ p ∈ S, (1 / ((p : ℝ) ^ 2)) :=
    Finset.prod_le_prod₀ (fun p _ => localS0Factor_nonneg P₀ S z₁ z₂ p)
      (fun p hp => localS0Factor_mem_le P₀ z₁ z₂ hp)
  calc (∏ p ∈ oddPrimesLe P₀ \ S, localS0Factor P₀ S z₁ z₂ p) *
        (∏ p ∈ S, localS0Factor P₀ S z₁ z₂ p)
      ≤ 1 * (∏ p ∈ S, localS0Factor P₀ S z₁ z₂ p) :=
        mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun p _ => localS0Factor_nonneg P₀ S z₁ z₂ p)
    _ = ∏ p ∈ S, localS0Factor P₀ S z₁ z₂ p := one_mul _
    _ ≤ ∏ p ∈ S, (1 / ((p : ℝ) ^ 2)) := h2

/-- Elementary divisor-power bound: for `n ≠ 0` and any subset `U ⊆ n.primeFactors`,
`∏ p ∈ U, (padicValNat p n + 2) ≤ (n.divisors.card)^2` (and `∏ p ∈ U, (padicValNat p n + 1) ≤ n.divisors.card`). -/
lemma prod_padicValNat_add_one_le_divisors {n : ℕ} (hn : n ≠ 0) (U : Finset ℕ)
    (hU : U ⊆ n.primeFactors) :
    (∏ p ∈ U, ((padicValNat p n + 1 : ℕ) : ℝ)) ≤ (n.divisors.card : ℝ) := by
  have hfac : ∀ p ∈ n.primeFactors, padicValNat p n = n.factorization p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [Nat.factorization_def n hpr, Nat.padicValNat_def]
  have h1 : ∏ p ∈ U, (padicValNat p n + 1) ≤ ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
    calc ∏ p ∈ U, (padicValNat p n + 1)
        = ∏ p ∈ U, (n.factorization p + 1) :=
          Finset.prod_congr rfl fun p hp => by rw [hfac p (hU hp)]
      _ ≤ ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
          Finset.prod_le_prod_of_subset_of_one_le' hU (fun p _ _ => by omega)
  have hdiv : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
    Nat.card_divisors hn
  rw [hdiv]
  exact_mod_cast h1

lemma prod_padicValNat_add_two_le_divisors_sq {n : ℕ} (hn : n ≠ 0) (U : Finset ℕ)
    (hU : U ⊆ n.primeFactors) :
    (∏ p ∈ U, ((padicValNat p n + 2 : ℕ) : ℝ)) ≤ ((n.divisors.card : ℝ) ^ 2) := by
  have h1 : ∀ p ∈ U, ((padicValNat p n + 2 : ℕ) : ℝ) ≤ (((padicValNat p n + 1 : ℕ) : ℝ) ^ 2) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors (hU hp)
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors (hU hp)
    have hge1 : 1 ≤ padicValNat p n := by
      rw [Nat.padicValNat_def, ← Nat.factorization_def n hpr]
      exact (hpr.dvd_iff_one_le_factorization hn).mp hdvd
    have hnat : padicValNat p n + 2 ≤ (padicValNat p n + 1) ^ 2 := by nlinarith
    exact_mod_cast hnat
  calc ∏ p ∈ U, ((padicValNat p n + 2 : ℕ) : ℝ)
      ≤ ∏ p ∈ U, (((padicValNat p n + 1 : ℕ) : ℝ) ^ 2) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) h1
    _ = (∏ p ∈ U, ((padicValNat p n + 1 : ℕ) : ℝ)) ^ 2 := by rw [Finset.prod_pow]
    _ ≤ (n.divisors.card : ℝ) ^ 2 := by
        have hle := prod_padicValNat_add_one_le_divisors hn U hU
        have hnn : (0 : ℝ) ≤ ∏ p ∈ U, ((padicValNat p n + 1 : ℕ) : ℝ) :=
          Finset.prod_nonneg fun _ _ => by positivity
        nlinarith

/-- Universal upper bound on `oddLocalDensityS2`:
`oddLocalDensityS2 P₀ S z₁ z₂ ≤ τ(|gCross|)^2 * ∏_{p ∈ S} (if p ∣ gCross then 1/p else 1/p^2)`. -/
theorem oddLocalDensityS2_le {P₀ : ℕ} {S : Finset ℕ} {z₁ z₂ : GaussianInt}
    (hS : S ⊆ oddPrimesLe P₀) (hz₁ : IsPrimitive z₁) (hz₂ : IsPrimitive z₂)
    (hz1_ne : z₁.norm ≠ 0) (hz2_ne : z₂.norm ≠ 0) (hcross : gCross z₁ z₂ ≠ 0) :
    oddLocalDensityS2 P₀ S z₁ z₂ ≤
      (((gCross z₁ z₂).natAbs.divisors.card : ℝ) ^ 2) *
        ∏ p ∈ S, (if (p : ℤ) ∣ gCross z₁ z₂ then 1 / (p : ℝ) else 1 / ((p : ℝ) ^ 2)) := by
  rw [oddLocalDensityS2_eq_prod_oddPrimesLe_mul_big hS hz1_ne hz2_ne hcross]
  have hcross_ne : (gCross z₁ z₂).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hcross
  set D := (gCross z₁ z₂).natAbs.primeFactors
  have hdisj_all : Disjoint (oddPrimesLe P₀) (bigOddPrimes P₀ z₁ z₂) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have hle := (mem_oddPrimesLe_iff.mp h1).2.2
    have hgt := (mem_bigOddPrimes_iff.mp h2).2.2.1
    omega
  -- Split `oddPrimesLe P₀` into `S` and `oddPrimesLe P₀ \ S`, and merge the `∉ S` primes with `bigOddPrimes`
  rw [← Finset.prod_sdiff hS]
  have hbig_eq : ∏ p ∈ bigOddPrimes P₀ z₁ z₂, localS2Factor P₀ ∅ z₁ z₂ p =
      ∏ p ∈ bigOddPrimes P₀ z₁ z₂, localS2Factor P₀ S z₁ z₂ p := by
    refine Finset.prod_congr rfl fun p hp => localS2Factor_congr_mem ?_
    have hgt := (mem_bigOddPrimes_iff.mp hp).2.2.1
    have hp_notS : p ∉ S := fun h => by
      have hle := (mem_oddPrimesLe_iff.mp (hS h)).2.2; omega
    simp [hp_notS]
  rw [hbig_eq]
  set U := (oddPrimesLe P₀ \ S) ∪ bigOddPrimes P₀ z₁ z₂
  have hdisj_U : Disjoint (oddPrimesLe P₀ \ S) (bigOddPrimes P₀ z₁ z₂) :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj_all
  have hmerge : (∏ p ∈ oddPrimesLe P₀ \ S, localS2Factor P₀ S z₁ z₂ p) *
      (∏ p ∈ S, localS2Factor P₀ S z₁ z₂ p) *
      (∏ p ∈ bigOddPrimes P₀ z₁ z₂, localS2Factor P₀ S z₁ z₂ p) =
      (∏ p ∈ U, localS2Factor P₀ S z₁ z₂ p) * (∏ p ∈ S, localS2Factor P₀ S z₁ z₂ p) := by
    rw [Finset.prod_union hdisj_U]; ring
  rw [hmerge]
  -- Bound `∏ p ∈ U` by `∏ p ∈ U ∩ D, (e_p + 1)` (factors `p ∉ D` are `≤ 1`)
  have hU_le : ∏ p ∈ U, localS2Factor P₀ S z₁ z₂ p ≤
      ∏ p ∈ U ∩ D, ((padicValNat p (gCross z₁ z₂).natAbs + 1 : ℕ) : ℝ) := by
    have hterm : ∀ p ∈ U, localS2Factor P₀ S z₁ z₂ p ≤
        if p ∈ D then ((padicValNat p (gCross z₁ z₂).natAbs + 1 : ℕ) : ℝ) else 1 := by
      intro p hp
      have hp_notS : p ∉ S := by
        rcases Finset.mem_union.mp hp with h1 | h2
        · exact (Finset.mem_sdiff.mp h1).2
        · intro hmem
          have hle := (mem_oddPrimesLe_iff.mp (hS hmem)).2.2
          have hgt := (mem_bigOddPrimes_iff.mp h2).2.2.1
          omega
      have hpr_odd : p.Prime ∧ Odd p := by
        rcases Finset.mem_union.mp hp with h1 | h2
        · have hi := mem_oddPrimesLe_iff.mp (Finset.mem_sdiff.mp h1).1
          exact ⟨hi.1, hi.2.1⟩
        · have hi := mem_bigOddPrimes_iff.mp h2
          exact ⟨hi.1, hi.2.1⟩
      by_cases hpD : p ∈ D
      · rw [if_pos hpD]
        exact localS2Factor_not_mem_le P₀ hpr_odd.1 hpr_odd.2 hp_notS hz₁ hz₂
      · rw [if_neg hpD]
        have hnd : ¬ (p : ℤ) ∣ gCross z₁ z₂ := fun hd =>
          hpD (Nat.mem_primeFactors.mpr ⟨hpr_odd.1, Int.natCast_dvd.mp hd, hcross_ne⟩)
        rw [localS2Factor_eq_localS0Factor_of_not_dvd S hpr_odd.1 (fun h => (hp_notS h).elim) hnd]
        exact localS0Factor_not_mem_le_one P₀ z₁ z₂ hp_notS
    calc ∏ p ∈ U, localS2Factor P₀ S z₁ z₂ p
        ≤ ∏ p ∈ U, (if p ∈ D then ((padicValNat p (gCross z₁ z₂).natAbs + 1 : ℕ) : ℝ) else 1) :=
          Finset.prod_le_prod₀ (fun p _ => localS2Factor_nonneg P₀ S z₁ z₂ p) hterm
      _ = ∏ p ∈ U ∩ D, ((padicValNat p (gCross z₁ z₂).natAbs + 1 : ℕ) : ℝ) := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
          rfl
  -- Bound `∏ p ∈ S` by `(∏ p ∈ S ∩ D, (e_p + 2)) * (∏ p ∈ S, if p ∣ gCross then 1/p else 1/p^2)`
  have hS_le : ∏ p ∈ S, localS2Factor P₀ S z₁ z₂ p ≤
      (∏ p ∈ S ∩ D, ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ)) *
      (∏ p ∈ S, (if (p : ℤ) ∣ gCross z₁ z₂ then 1 / (p : ℝ) else 1 / ((p : ℝ) ^ 2))) := by
    have hsplit : ∀ p ∈ S,
        (if (p : ℤ) ∣ gCross z₁ z₂ then ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ) / (p : ℝ)
         else 1 / ((p : ℝ) ^ 2)) =
        (if p ∈ D then ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ) else 1) *
        (if (p : ℤ) ∣ gCross z₁ z₂ then 1 / (p : ℝ) else 1 / ((p : ℝ) ^ 2)) := by
      intro p hp
      have hpr := (mem_oddPrimesLe_iff.mp (hS hp)).1
      have hiff : p ∈ D ↔ (p : ℤ) ∣ gCross z₁ z₂ := by
        simp only [D, Nat.mem_primeFactors]
        constructor
        · rintro ⟨_, hd, _⟩; exact Int.natCast_dvd.mpr hd
        · intro hd; exact ⟨hpr, Int.natCast_dvd.mp hd, hcross_ne⟩
      by_cases hd : (p : ℤ) ∣ gCross z₁ z₂
      · simp only [hd, hiff.mpr hd, ↓reduceIte]; ring
      · simp only [hd, mt hiff.mp hd, ↓reduceIte, one_mul]
    calc ∏ p ∈ S, localS2Factor P₀ S z₁ z₂ p
        ≤ ∏ p ∈ S, (if (p : ℤ) ∣ gCross z₁ z₂ then
            ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ) / (p : ℝ) else 1 / ((p : ℝ) ^ 2)) :=
          Finset.prod_le_prod₀ (fun p _ => localS2Factor_nonneg P₀ S z₁ z₂ p) (fun p hp => by
            have hi := mem_oddPrimesLe_iff.mp (hS hp)
            exact localS2Factor_mem_le P₀ hi.1 hi.2.1 hp hi.2.2 hz₁ hz₂)
      _ = ∏ p ∈ S, ((if p ∈ D then ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ) else 1) *
            (if (p : ℤ) ∣ gCross z₁ z₂ then 1 / (p : ℝ) else 1 / ((p : ℝ) ^ 2))) :=
          Finset.prod_congr rfl hsplit
      _ = (∏ p ∈ S, (if p ∈ D then ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ) else 1)) *
            (∏ p ∈ S, (if (p : ℤ) ∣ gCross z₁ z₂ then 1 / (p : ℝ) else 1 / ((p : ℝ) ^ 2))) := by
          rw [Finset.prod_mul_distrib]
      _ = (∏ p ∈ S ∩ D, ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ)) *
            (∏ p ∈ S, (if (p : ℤ) ∣ gCross z₁ z₂ then 1 / (p : ℝ) else 1 / ((p : ℝ) ^ 2))) := by
          congr 1
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
          rfl
  -- Combine `U ∩ D` and `S ∩ D` (disjoint subsets of `D`): every factor `≤ e_p + 2`
  have hdisj_UD_SD : Disjoint (U ∩ D) (S ∩ D) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have hpS := (Finset.mem_inter.mp h2).1
    rcases Finset.mem_union.mp (Finset.mem_inter.mp h1).1 with h1a | h1b
    · exact (Finset.mem_sdiff.mp h1a).2 hpS
    · have hle := (mem_oddPrimesLe_iff.mp (hS hpS)).2.2
      have hgt := (mem_bigOddPrimes_iff.mp h1b).2.2.1
      omega
  have hcomb : (∏ p ∈ U ∩ D, ((padicValNat p (gCross z₁ z₂).natAbs + 1 : ℕ) : ℝ)) *
      (∏ p ∈ S ∩ D, ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ)) ≤
      ((gCross z₁ z₂).natAbs.divisors.card : ℝ) ^ 2 := by
    have h1 : ∏ p ∈ U ∩ D, ((padicValNat p (gCross z₁ z₂).natAbs + 1 : ℕ) : ℝ) ≤
        ∏ p ∈ U ∩ D, ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun p _ => by exact_mod_cast (by omega : padicValNat p (gCross z₁ z₂).natAbs + 1 ≤ padicValNat p (gCross z₁ z₂).natAbs + 2))
    calc (∏ p ∈ U ∩ D, ((padicValNat p (gCross z₁ z₂).natAbs + 1 : ℕ) : ℝ)) *
          (∏ p ∈ S ∩ D, ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ))
        ≤ (∏ p ∈ U ∩ D, ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ)) *
          (∏ p ∈ S ∩ D, ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun _ _ => by positivity)
      _ = ∏ p ∈ (U ∩ D) ∪ (S ∩ D), ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ) :=
          (Finset.prod_union hdisj_UD_SD).symm
      _ ≤ ((gCross z₁ z₂).natAbs.divisors.card : ℝ) ^ 2 :=
          prod_padicValNat_add_two_le_divisors_sq hcross_ne _
            (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  have hnn_U : 0 ≤ ∏ p ∈ U, localS2Factor P₀ S z₁ z₂ p :=
    Finset.prod_nonneg fun p _ => localS2Factor_nonneg P₀ S z₁ z₂ p
  have hnn_S : 0 ≤ ∏ p ∈ S, localS2Factor P₀ S z₁ z₂ p :=
    Finset.prod_nonneg fun p _ => localS2Factor_nonneg P₀ S z₁ z₂ p
  have hnn_rhs : 0 ≤ ∏ p ∈ S, (if (p : ℤ) ∣ gCross z₁ z₂ then 1 / (p : ℝ) else 1 / ((p : ℝ) ^ 2)) :=
    Finset.prod_nonneg fun p _ => by split_ifs <;> positivity
  calc (∏ p ∈ U, localS2Factor P₀ S z₁ z₂ p) * (∏ p ∈ S, localS2Factor P₀ S z₁ z₂ p)
      ≤ (∏ p ∈ U ∩ D, ((padicValNat p (gCross z₁ z₂).natAbs + 1 : ℕ) : ℝ)) *
        ((∏ p ∈ S ∩ D, ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ)) *
         (∏ p ∈ S, (if (p : ℤ) ∣ gCross z₁ z₂ then 1 / (p : ℝ) else 1 / ((p : ℝ) ^ 2)))) :=
        mul_le_mul hU_le hS_le hnn_S (Finset.prod_nonneg fun _ _ => by positivity)
    _ = ((∏ p ∈ U ∩ D, ((padicValNat p (gCross z₁ z₂).natAbs + 1 : ℕ) : ℝ)) *
         (∏ p ∈ S ∩ D, ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ))) *
        (∏ p ∈ S, (if (p : ℤ) ∣ gCross z₁ z₂ then 1 / (p : ℝ) else 1 / ((p : ℝ) ^ 2))) := by ring
    _ ≤ ((gCross z₁ z₂).natAbs.divisors.card : ℝ) ^ 2 *
        (∏ p ∈ S, (if (p : ℤ) ∣ gCross z₁ z₂ then 1 / (p : ℝ) else 1 / ((p : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_right hcomb hnn_rhs

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
